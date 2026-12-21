"""Tests for Pydantic configuration models (target: full coverage of config.py)."""

import json
from collections.abc import Callable
from pathlib import Path
from typing import cast

import pytest
from pydantic import ValidationError

from scheduler import validate_combined_config_data
from scheduler.config import (
    ClassPattern,
    CombinedConfig,
    CourseConfig,
    Day,
    FacultyConfig,
    LabConfig,
    Meeting,
    OptimizerFlags,
    RoomConfig,
    SchedulerConfig,
    StrictBaseModel,
    TimeBlock,
    TimeRange,
    TimeSlotConfig,
)
from scheduler.scheduler import load_config_from_file
from scheduler.time_slot_generator import TimeSlotGenerator
from tests.scenario_builders import minimal_config_data


def _faculty_times(raw: dict[str, list[str | TimeRange]]) -> dict[Day, list[TimeRange]]:
    """Pydantic coerces time-range strings; ty needs an explicit cast for test literals."""
    return cast(dict[Day, list[TimeRange]], raw)


class SampleStrict(StrictBaseModel):
    """Concrete model for StrictBaseModel behavior tests."""

    name: str
    value: int = 0


# --- TimeBlock / TimeRange ---


@pytest.mark.parametrize(
    ("start", "end"),
    [("09:00", "17:00"), ("00:00", "23:59"), ("09:00", "09:01")],
)
def test_time_block_valid(start: str, end: str) -> None:
    tb = TimeBlock(start=start, spacing=60, end=end)
    assert tb.start == start
    assert tb.spacing == 60


def test_time_block_invalid_end_before_start() -> None:
    with pytest.raises(ValidationError):
        TimeBlock(start="17:00", spacing=30, end="09:00")


def test_time_range_valid_and_str() -> None:
    tr = TimeRange(start="10:00", end="12:00")
    assert str(tr) == "10:00-12:00"


def test_time_range_from_string() -> None:
    tr = TimeRange.from_string("08:30-16:45")
    assert tr.start == "08:30"
    assert tr.end == "16:45"


def test_time_range_invalid_order() -> None:
    with pytest.raises(ValidationError):
        TimeRange(start="12:00", end="10:00")


# --- Meeting / ClassPattern ---


def test_meeting_optional_start_time_and_lab_default() -> None:
    m = Meeting(day="MON", duration=50)
    assert m.start_time is None
    assert m.lab is False


def test_meeting_with_start_time() -> None:
    m = Meeting(day="TUE", start_time="10:00", duration=75, lab=True)
    assert m.lab is True


def test_meeting_invalid_day() -> None:
    with pytest.raises(ValidationError):
        Meeting.model_validate({"day": "SAT", "duration": 50})


def test_class_pattern_valid() -> None:
    p = ClassPattern(
        credits=3,
        meetings=[Meeting(day="MON", duration=50), Meeting(day="WED", duration=50)],
    )
    assert not p.disabled


def test_class_pattern_empty_meetings() -> None:
    with pytest.raises(ValidationError, match="At least one meeting"):
        ClassPattern(credits=3, meetings=[])


def test_class_pattern_duplicate_days() -> None:
    with pytest.raises(ValidationError, match="Duplicate meeting days"):
        ClassPattern(
            credits=3,
            meetings=[Meeting(day="MON", duration=50), Meeting(day="MON", duration=50)],
        )


def test_class_pattern_disabled_and_start_time() -> None:
    p = ClassPattern(
        credits=4,
        meetings=[Meeting(day="MON", duration=110), Meeting(day="WED", duration=110)],
        disabled=True,
        start_time="10:00",
    )
    assert p.disabled
    assert p.start_time == "10:00"


def test_class_pattern_rejects_multiple_lab_meetings() -> None:
    with pytest.raises(ValidationError, match="at most one lab"):
        ClassPattern(
            credits=4,
            meetings=[Meeting(day="MON", duration=50, lab=True), Meeting(day="WED", duration=50, lab=True)],
        )


# --- TimeSlotConfig ---


def _valid_times() -> dict:
    block = {"start": "08:00", "spacing": 60, "end": "20:00"}
    return {d: [block] for d in ("MON", "TUE", "WED", "THU", "FRI")}


def test_time_slot_config_defaults() -> None:
    cfg = TimeSlotConfig(
        times=_valid_times(),
        classes=[ClassPattern(credits=3, meetings=[Meeting(day="MON", duration=50)])],
    )
    assert cfg.max_time_gap == 30
    assert cfg.min_time_overlap == 45


def test_time_slot_config_missing_day() -> None:
    times = _valid_times()
    del times["FRI"]
    with pytest.raises(ValidationError, match="No time blocks defined for FRI"):
        TimeSlotConfig(
            times=times,
            classes=[ClassPattern(credits=3, meetings=[Meeting(day="MON", duration=50)])],
        )


def test_time_slot_config_empty_blocks_for_day() -> None:
    times = _valid_times()
    times["MON"] = []
    with pytest.raises(ValidationError, match="No time blocks defined for MON"):
        TimeSlotConfig(
            times=times,
            classes=[ClassPattern(credits=3, meetings=[Meeting(day="MON", duration=50)])],
        )


def test_time_slot_config_invalid_day_via_validate() -> None:
    """Hit defensive branch when ``times`` contains a non-weekday key (e.g. via ``model_construct``)."""
    b = [TimeBlock(start="08:00", spacing=60, end="20:00")]
    cfg = TimeSlotConfig.model_construct(
        times=cast(dict[Day, list[TimeBlock]], {"BAD": b, "MON": b, "TUE": b, "WED": b, "THU": b, "FRI": b}),
        classes=[ClassPattern(credits=3, meetings=[Meeting(day="MON", duration=50)])],
        max_time_gap=30,
        min_time_overlap=45,
    )
    with pytest.raises(ValueError, match="Invalid day"):
        cast(Callable[[], None], cfg.validate)()


def test_time_slot_config_invalid_day_key() -> None:
    times = _valid_times()
    times["SAT"] = [{"start": "09:00", "spacing": 60, "end": "17:00"}]  # type: ignore[assignment]
    with pytest.raises(ValidationError, match="MON.*FRI|literal_error"):
        TimeSlotConfig(
            times=times,
            classes=[ClassPattern(credits=3, meetings=[Meeting(day="MON", duration=50)])],
        )


def test_time_slot_config_no_classes() -> None:
    with pytest.raises(ValidationError, match="At least one class pattern"):
        TimeSlotConfig(times=_valid_times(), classes=[])


def test_time_slot_config_all_disabled_patterns() -> None:
    with pytest.raises(ValidationError, match="All class patterns are disabled"):
        TimeSlotConfig(
            times=_valid_times(),
            classes=[
                ClassPattern(
                    credits=3,
                    meetings=[Meeting(day="MON", duration=50)],
                    disabled=True,
                )
            ],
        )


def test_meeting_start_time_overrides_pattern_start_time() -> None:
    config = TimeSlotConfig(
        times=_valid_times(),
        classes=[
            ClassPattern(
                credits=3,
                start_time="09:00",
                meetings=[Meeting(day="MON", start_time="12:00", duration=50)],
            )
        ],
    )
    slots = TimeSlotGenerator(config).time_slots(3)
    assert {slot.times[0].start.value for slot in slots} == {12 * 60}


def test_time_slot_generator_cache_does_not_expose_mutable_results() -> None:
    config = CombinedConfig.model_validate(minimal_config_data()).time_slot_config
    generator = TimeSlotGenerator(config)
    first = generator.time_slots(4)
    expected = str(first[0])
    first.clear()

    second = generator.time_slots(4)
    second[0].times.clear()
    config.classes[0].disabled = True

    assert generator.time_slots(4)
    assert str(generator.time_slots(4)[0]) == expected


# --- FacultyConfig ---


def test_faculty_config_times_from_strings() -> None:
    f = FacultyConfig(
        name="DrX",
        maximum_credits=12,
        minimum_credits=3,
        unique_course_limit=2,
        times=_faculty_times({"MON": ["09:00-12:00", "14:00-17:00"], "TUE": ["10:00-11:00"]}),
    )
    assert f.times["MON"][0].start == "09:00"
    assert f.times["MON"][0].end == "12:00"


def test_faculty_convert_times_non_dict_returns_unchanged() -> None:
    assert FacultyConfig._convert_time_strings(None) is None


def test_faculty_config_times_passthrough_time_range_objects() -> None:
    tr = TimeRange(start="09:00", end="12:00")
    f = FacultyConfig(
        name="DrTR",
        maximum_credits=6,
        minimum_credits=0,
        unique_course_limit=1,
        times=_faculty_times({"MON": [tr]}),
    )
    assert f.times["MON"][0] is tr


def test_faculty_config_mandatory_days_list_to_set() -> None:
    f = FacultyConfig(
        name="DrY",
        maximum_credits=12,
        minimum_credits=0,
        unique_course_limit=1,
        times=_faculty_times({"MON": ["09:00-17:00"], "WED": ["09:00-17:00"]}),
        mandatory_days={"MON", "WED"},
    )
    assert f.mandatory_days == {"MON", "WED"}


def test_faculty_config_mandatory_days_coerced_from_list_via_model_validate() -> None:
    """Config/JSON uses lists; validator coerces to set."""
    data = {
        "name": "DrY",
        "maximum_credits": 12,
        "minimum_credits": 0,
        "unique_course_limit": 1,
        "times": {"MON": ["09:00-17:00"], "WED": ["09:00-17:00"]},
        "mandatory_days": ["MON", "WED"],
    }
    f = FacultyConfig.model_validate(data)
    assert f.mandatory_days == {"MON", "WED"}


def test_faculty_config_mandatory_days_coerced_from_tuple_via_model_validate() -> None:
    """Config/JSON may use tuples; validator coerces to set."""
    data = {
        "name": "DrZ",
        "maximum_credits": 12,
        "minimum_credits": 0,
        "unique_course_limit": 1,
        "times": {"MON": ["09:00-17:00"]},
        "mandatory_days": ("MON",),
    }
    f = FacultyConfig.model_validate(data)
    assert f.mandatory_days == {"MON"}


def test_faculty_config_mandatory_days_already_set() -> None:
    f = FacultyConfig(
        name="DrSet",
        maximum_credits=12,
        minimum_credits=0,
        unique_course_limit=1,
        times=_faculty_times({"MON": ["09:00-17:00"], "WED": ["09:00-17:00"]}),
        mandatory_days={"MON"},
    )
    assert f.mandatory_days == {"MON"}


def test_faculty_config_min_gt_max() -> None:
    with pytest.raises(ValidationError, match="Minimum credits"):
        FacultyConfig(
            name="DrA",
            maximum_credits=3,
            minimum_credits=10,
            unique_course_limit=1,
            times=_faculty_times({"MON": ["09:00-17:00"]}),
        )


def test_faculty_config_maximum_days_lt_mandatory() -> None:
    with pytest.raises(ValidationError, match="maximum_days"):
        FacultyConfig(
            name="DrB",
            maximum_credits=12,
            minimum_credits=0,
            unique_course_limit=3,
            maximum_days=1,
            times=_faculty_times({"MON": ["09:00-17:00"], "WED": ["09:00-17:00"]}),
            mandatory_days={"MON", "WED"},
        )


def test_faculty_config_mandatory_not_in_times() -> None:
    with pytest.raises(ValidationError, match="Mandatory days"):
        FacultyConfig(
            name="DrC",
            maximum_credits=12,
            minimum_credits=0,
            unique_course_limit=1,
            times=_faculty_times({"TUE": ["09:00-17:00"]}),
            mandatory_days={"MON"},
        )


def test_faculty_preferences_optional() -> None:
    f = FacultyConfig(
        name="DrD",
        maximum_credits=6,
        minimum_credits=0,
        unique_course_limit=1,
        times=_faculty_times({"MON": ["09:00-17:00"]}),
        course_preferences={"CS101": 5},
        room_preferences={"RoomA": 10},
        lab_preferences={"Lab1": 0},
    )
    assert f.course_preferences["CS101"] == 5


# --- SchedulerConfig cross-refs & uniqueness ---


def _minimal_scheduler_kwargs():
    return {
        "rooms": [{"name": "R1", "capacity": 30}],
        "labs": [{"name": "L1", "capacity": 30}],
        "courses": [
            CourseConfig(
                course_id="CS101",
                credits=3,
                capacity=30,
                room=["R1"],
                lab=["L1"],
                conflicts=[],
                faculty=["F1"],
            )
        ],
        "faculty": [
            FacultyConfig(
                name="F1",
                maximum_credits=12,
                minimum_credits=3,
                unique_course_limit=1,
                times=_faculty_times({"MON": ["09:00-17:00"]}),
            )
        ],
    }


@pytest.mark.parametrize("field", ["courses", "faculty"])
def test_scheduler_config_requires_nonempty_courses_and_faculty(field: str) -> None:
    kwargs = _minimal_scheduler_kwargs()
    kwargs[field] = []

    with pytest.raises(ValidationError) as error:
        SchedulerConfig(**kwargs)

    assert error.value.errors()[0]["loc"] == (field,)


@pytest.mark.parametrize(
    "mutate,expected_path",
    [
        (lambda data: data["config"]["courses"][0].update({"course_id": " "}), "/config/courses/0/course_id"),
        (lambda data: data["config"]["faculty"][0].update({"name": "\t"}), "/config/faculty/0/name"),
        (lambda data: data["config"]["courses"][0].update({"room": ["missing"]}), "/config/courses/0/room/0"),
        (lambda data: data["config"]["courses"][0].update({"lab": ["missing"]}), "/config/courses/0/lab/0"),
        (lambda data: data["config"]["courses"][0].update({"faculty": ["missing"]}), "/config/courses/0/faculty/0"),
        (
            lambda data: data["config"]["courses"][0].update({"alternate_faculty": ["missing"]}),
            "/config/courses/0/alternate_faculty/0",
        ),
    ],
)
def test_raw_validation_reports_precise_identity_and_reference_paths(mutate, expected_path: str) -> None:
    data = minimal_config_data()
    mutate(data)

    result = validate_combined_config_data(data)

    assert result.is_valid is False
    assert result.diagnostics[0].path == expected_path


@pytest.mark.parametrize(
    ("target", "expected_path"),
    [("room", "/config/rooms/0/times/MON"), ("faculty", "/config/faculty/0/times/MON")],
)
def test_raw_validation_handles_malformed_availability_collections(target: str, expected_path: str) -> None:
    data = minimal_config_data()
    if target == "room":
        data["config"]["rooms"][0]["times"] = {"MON": None}
    else:
        data["config"]["faculty"][0]["times"] = {"MON": None}

    result = validate_combined_config_data(data)

    assert result.is_valid is False
    assert result.diagnostics[0].path == expected_path


@pytest.mark.parametrize("model", [RoomConfig, LabConfig])
def test_resource_config_requires_nonblank_name_and_positive_capacity(model) -> None:
    assert model(name="Resource", capacity=1).capacity == 1
    with pytest.raises(ValidationError, match="must not be blank"):
        model(name="   ", capacity=1)
    with pytest.raises(ValidationError):
        model(name="Resource", capacity=0)


@pytest.mark.parametrize(
    "constructor,field,value",
    [
        (RoomConfig, "name", " Room"),
        (CourseConfig, "course_id", "CS101 "),
        (FacultyConfig, "name", " F1"),
    ],
)
def test_identifiers_reject_surrounding_whitespace(constructor, field: str, value: str) -> None:
    if constructor is RoomConfig:
        kwargs = {"name": "R1", "capacity": 1}
    elif constructor is CourseConfig:
        kwargs = {
            "course_id": "CS101",
            "credits": 3,
            "capacity": 1,
            "room": ["R1"],
            "lab": [],
            "conflicts": [],
            "faculty": ["F1"],
        }
    else:
        kwargs = {
            "name": "F1",
            "maximum_credits": 0,
            "minimum_credits": 0,
            "unique_course_limit": 1,
            "times": {},
        }
    kwargs[field] = value

    with pytest.raises(ValidationError, match="leading or trailing whitespace"):
        constructor(**kwargs)


def test_strict_capacity_schema_rejects_legacy_resources_and_missing_section_capacity() -> None:
    data = json.loads((Path(__file__).parent / "fixtures" / "minimal_config.json").read_text(encoding="utf-8"))
    data["config"]["rooms"] = ["R1"]
    del data["config"]["courses"][0]["capacity"]

    with pytest.raises(ValidationError) as caught:
        CombinedConfig.model_validate(data)

    locations = {tuple(error["loc"]) for error in caught.value.errors()}
    assert ("config", "rooms", 0) in locations
    assert ("config", "courses", 0, "capacity") in locations


def test_scheduler_config_valid() -> None:
    SchedulerConfig(**_minimal_scheduler_kwargs())


@pytest.mark.parametrize(
    ("field", "value"),
    [("credits", 0), ("capacity", 0), ("faculty", [])],
)
def test_course_config_rejects_documented_invalid_values(field: str, value: object) -> None:
    values: dict[str, object] = {
        "course_id": "CS101",
        "credits": 3,
        "capacity": 30,
        "room": ["R1"],
        "lab": [],
        "conflicts": [],
        "faculty": ["F1"],
    }
    values[field] = value
    with pytest.raises(ValidationError):
        CourseConfig.model_validate(values)


def test_course_config_defaults_alternate_faculty_to_empty_list() -> None:
    course = CourseConfig(
        course_id="CS101",
        credits=3,
        capacity=30,
        room=["R1"],
        lab=[],
        conflicts=[],
        faculty=["F1"],
    )

    assert course.alternate_faculty == []


@pytest.mark.parametrize(
    ("field", "value"),
    [
        ("room", ["R1", "R1"]),
        ("lab", ["L1", "L1"]),
        ("conflicts", ["CS102", "CS102"]),
        ("faculty", ["F1", "F1"]),
        ("alternate_faculty", ["F1", "F1"]),
    ],
)
def test_course_config_rejects_duplicate_references(field: str, value: list[str]) -> None:
    values: dict[str, object] = {
        "course_id": "CS101",
        "credits": 3,
        "capacity": 30,
        "room": ["R1"],
        "lab": [],
        "conflicts": [],
        "faculty": ["F1"],
    }
    values[field] = value

    with pytest.raises(ValidationError, match="must not contain duplicate names") as error:
        CourseConfig.model_validate(values)

    assert error.value.errors()[0]["loc"] == (field,)


def test_scheduler_config_rejects_empty_rooms() -> None:
    kwargs = _minimal_scheduler_kwargs()
    kwargs["rooms"] = []
    with pytest.raises(ValidationError):
        SchedulerConfig(**kwargs)


def test_scheduler_config_duplicate_rooms() -> None:
    kw = _minimal_scheduler_kwargs()
    kw["rooms"] = [{"name": "R1", "capacity": 30}, {"name": "R1", "capacity": 40}]
    with pytest.raises(ValidationError, match="Duplicate room") as caught:
        SchedulerConfig(**kw)
    assert caught.value.errors()[0]["loc"] == ("rooms", 1, "name")


def test_scheduler_config_duplicate_labs() -> None:
    kw = _minimal_scheduler_kwargs()
    kw["labs"] = [{"name": "L1", "capacity": 30}, {"name": "L1", "capacity": 40}]
    with pytest.raises(ValidationError, match="Duplicate lab"):
        SchedulerConfig(**kw)


def test_raw_validation_reports_duplicate_resource_item_path() -> None:
    data = minimal_config_data()
    data["config"]["rooms"].append({"name": "R1", "capacity": 40})

    result = validate_combined_config_data(data)

    assert result.is_valid is False
    assert result.diagnostics[0].path == "/config/rooms/1/name"


def test_scheduler_config_duplicate_faculty() -> None:
    kw = _minimal_scheduler_kwargs()
    kw["faculty"] = [
        FacultyConfig(
            name="F1",
            maximum_credits=12,
            minimum_credits=0,
            unique_course_limit=1,
            times=_faculty_times({"MON": ["09:00-17:00"]}),
        ),
        FacultyConfig(
            name="F1",
            maximum_credits=6,
            minimum_credits=0,
            unique_course_limit=1,
            times=_faculty_times({"TUE": ["09:00-17:00"]}),
        ),
    ]
    with pytest.raises(ValidationError, match="Duplicate faculty"):
        SchedulerConfig(**kw)


def test_scheduler_config_invalid_course_room() -> None:
    kw = _minimal_scheduler_kwargs()
    kw["courses"] = [
        CourseConfig(
            course_id="CS101",
            credits=3,
            capacity=30,
            room=["Nope"],
            lab=["L1"],
            conflicts=[],
            faculty=["F1"],
        )
    ]
    with pytest.raises(ValidationError, match="invalid rooms"):
        SchedulerConfig(**kw)


def test_scheduler_config_invalid_course_lab() -> None:
    kw = _minimal_scheduler_kwargs()
    kw["courses"] = [
        CourseConfig(
            course_id="CS101",
            credits=3,
            capacity=30,
            room=["R1"],
            lab=["BadLab"],
            conflicts=[],
            faculty=["F1"],
        )
    ]
    with pytest.raises(ValidationError, match="invalid labs"):
        SchedulerConfig(**kw)


def test_scheduler_config_invalid_conflict_course() -> None:
    kw = _minimal_scheduler_kwargs()
    kw["courses"] = [
        CourseConfig(
            course_id="CS101",
            credits=3,
            capacity=30,
            room=["R1"],
            lab=["L1"],
            conflicts=["MISSING"],
            faculty=["F1"],
        )
    ]
    with pytest.raises(ValidationError, match="invalid conflict"):
        SchedulerConfig(**kw)


def test_scheduler_config_self_conflict() -> None:
    kw = _minimal_scheduler_kwargs()
    kw["courses"] = [
        CourseConfig(
            course_id="CS101",
            credits=3,
            capacity=30,
            room=["R1"],
            lab=["L1"],
            conflicts=["CS101"],
            faculty=["F1"],
        )
    ]
    with pytest.raises(ValidationError, match="cannot conflict with itself"):
        SchedulerConfig(**kw)


def test_scheduler_config_invalid_course_faculty() -> None:
    kw = _minimal_scheduler_kwargs()
    kw["courses"] = [
        CourseConfig(
            course_id="CS101",
            credits=3,
            capacity=30,
            room=["R1"],
            lab=["L1"],
            conflicts=[],
            faculty=["Nobody"],
        )
    ]
    with pytest.raises(ValidationError, match="invalid faculty"):
        SchedulerConfig(**kw)


def test_scheduler_config_derives_null_course_faculty_from_preferences() -> None:
    kwargs = _minimal_scheduler_kwargs()
    kwargs["courses"] = [
        CourseConfig(
            course_id="CS101",
            credits=3,
            capacity=30,
            room=["R1"],
            lab=["L1"],
            conflicts=[],
            faculty=None,
        )
    ]
    kwargs["faculty"] = [
        FacultyConfig(
            name="F1",
            maximum_credits=12,
            minimum_credits=3,
            unique_course_limit=1,
            times=_faculty_times({"MON": ["09:00-17:00"]}),
            course_preferences={"CS101": 5},
        )
    ]
    SchedulerConfig(**kwargs)


def test_scheduler_config_rejects_null_course_faculty_without_preferences() -> None:
    kwargs = _minimal_scheduler_kwargs()
    kwargs["courses"] = [
        CourseConfig(
            course_id="CS101",
            credits=3,
            capacity=30,
            room=["R1"],
            lab=["L1"],
            conflicts=[],
            faculty=None,
        )
    ]
    with pytest.raises(ValidationError, match="no faculty course preferences"):
        SchedulerConfig(**kwargs)


def test_scheduler_config_invalid_faculty_course_pref() -> None:
    kw = _minimal_scheduler_kwargs()
    kw["faculty"] = [
        FacultyConfig(
            name="F1",
            maximum_credits=12,
            minimum_credits=0,
            unique_course_limit=1,
            times=_faculty_times({"MON": ["09:00-17:00"]}),
            course_preferences={"BAD": 5},
        )
    ]
    with pytest.raises(ValidationError, match="invalid courses in preferences"):
        SchedulerConfig(**kw)


def test_scheduler_config_invalid_faculty_room_pref() -> None:
    kw = _minimal_scheduler_kwargs()
    kw["faculty"] = [
        FacultyConfig(
            name="F1",
            maximum_credits=12,
            minimum_credits=0,
            unique_course_limit=1,
            times=_faculty_times({"MON": ["09:00-17:00"]}),
            room_preferences={"X": 1},
        )
    ]
    with pytest.raises(ValidationError, match="invalid rooms in preferences"):
        SchedulerConfig(**kw)


def test_scheduler_config_invalid_faculty_lab_pref() -> None:
    kw = _minimal_scheduler_kwargs()
    kw["faculty"] = [
        FacultyConfig(
            name="F1",
            maximum_credits=12,
            minimum_credits=0,
            unique_course_limit=1,
            times=_faculty_times({"MON": ["09:00-17:00"]}),
            lab_preferences={"Y": 1},
        )
    ]
    with pytest.raises(ValidationError, match="invalid labs in preferences"):
        SchedulerConfig(**kw)


# --- CombinedConfig & OptimizerFlags ---


def test_optimizer_flags_enum_values() -> None:
    assert OptimizerFlags.FACULTY_COURSE.value == "faculty_course"
    assert OptimizerFlags.PACK_LABS.value == "pack_labs"
    assert len(OptimizerFlags) == 7


def test_combined_config_optimizer_flags_from_strings() -> None:
    base = json.loads((Path(__file__).parent / "fixtures" / "minimal_config.json").read_text(encoding="utf-8"))
    base["optimizer_flags"] = ["faculty_course", "pack_rooms"]
    c = CombinedConfig(**base)
    assert OptimizerFlags.FACULTY_COURSE in c.optimizer_flags


def test_combined_config_optimizer_flags_validator_non_list() -> None:
    assert CombinedConfig._convert_optimizer_flags("skip") == "skip"


def test_combined_config_defaults() -> None:
    data = json.loads((Path(__file__).parent / "fixtures" / "minimal_config.json").read_text(encoding="utf-8"))
    del data["limit"]
    del data["optimizer_flags"]
    c = CombinedConfig(**data)
    assert c.limit == 10
    assert c.optimizer_flags == []


def test_combined_config_extra_forbidden() -> None:
    data = json.loads((Path(__file__).parent / "fixtures" / "minimal_config.json").read_text(encoding="utf-8"))
    data["bogus"] = 1
    with pytest.raises(ValidationError):
        CombinedConfig(**data)


def test_combined_config_requires_matching_course_pattern() -> None:
    data = json.loads((Path(__file__).parent / "fixtures" / "minimal_config.json").read_text(encoding="utf-8"))
    data["config"]["courses"][0]["credits"] = 99
    with pytest.raises(ValidationError, match="no enabled class pattern"):
        CombinedConfig(**data)


def test_combined_config_requires_matching_lab_pattern() -> None:
    data = json.loads((Path(__file__).parent / "fixtures" / "minimal_config.json").read_text(encoding="utf-8"))
    data["time_slot_config"]["classes"][0]["meetings"][0]["lab"] = False
    with pytest.raises(ValidationError, match="with a lab meeting"):
        CombinedConfig(**data)


# --- StrictBaseModel.edit_mode ---


def test_strict_edit_mode_success() -> None:
    m = SampleStrict(name="a")
    with m.edit_mode() as w:
        w.name = "b"
        w.value = 2
    assert m.name == "b"
    assert m.value == 2
    assert m.model_dump(exclude_unset=True) == {"name": "b", "value": 2}


def test_strict_edit_mode_preserves_unset_defaults() -> None:
    class Editable(StrictBaseModel):
        name: str
        value: int = 1

    model = Editable(name="before")
    with model.edit_mode() as working:
        working.name = "after"

    assert model.model_dump(exclude_unset=True) == {"name": "after"}


def test_strict_edit_mode_rollback() -> None:
    class StrictWithInt(StrictBaseModel):
        x: int

    m2 = StrictWithInt(x=1)
    with pytest.raises(ValidationError), m2.edit_mode() as w:
        w.x = "not_int"  # type: ignore[assignment]
    assert m2.x == 1


@pytest.mark.filterwarnings("ignore:.*Pydantic serializer warnings.*:UserWarning")
def test_strict_edit_mode_rollback_on_rebuild() -> None:
    """Invalid nested state passes assignment but fails full model rebuild (covers ``raise e`` path)."""

    class BrokenList(StrictBaseModel):
        items: list[int]

    m = BrokenList(items=[1])
    with pytest.raises(ValidationError), m.edit_mode() as w:
        w.items.append("bad")  # type: ignore[arg-type]
    assert m.items == [1]


# --- Type alias strictness (via models) ---


@pytest.mark.parametrize("t", ["00:00", "09:30", "22:00"])
def test_time_string_valid(t: str) -> None:
    TimeBlock(start=t, spacing=1, end="23:59")


@pytest.mark.parametrize("t", ["24:00", "9:30", "10:60", ""])
def test_time_string_invalid(t: str) -> None:
    with pytest.raises(ValidationError):
        TimeBlock(start=t, spacing=1, end="23:59")  # type: ignore[arg-type]


@pytest.mark.parametrize("p", [0, 5, 10])
def test_preference_valid(p: int) -> None:
    FacultyConfig(
        name="P",
        maximum_credits=1,
        minimum_credits=0,
        unique_course_limit=1,
        times=_faculty_times({"MON": ["09:00-10:00"]}),
        course_preferences={"CS101": p},
    )


@pytest.mark.parametrize("p", [-1, 11])
def test_preference_invalid(p: int) -> None:
    with pytest.raises(ValidationError):
        FacultyConfig(
            name="P",
            maximum_credits=1,
            minimum_credits=0,
            unique_course_limit=1,
            times=_faculty_times({"MON": ["09:00-10:00"]}),
            course_preferences={"CS101": p},  # type: ignore[arg-type]
        )


def test_load_config_from_file_valid(minimal_config_path: Path) -> None:
    c = load_config_from_file(CombinedConfig, str(minimal_config_path))
    assert isinstance(c, CombinedConfig)


def test_load_config_from_file_missing() -> None:
    with pytest.raises(FileNotFoundError):
        load_config_from_file(CombinedConfig, "/nonexistent/path/config.json")


def test_load_config_from_file_bad_json(tmp_path: Path) -> None:
    p = tmp_path / "bad.json"
    p.write_text("{ not json", encoding="utf-8")
    with pytest.raises(json.JSONDecodeError):
        load_config_from_file(CombinedConfig, str(p))


def test_load_config_from_file_reports_nonobject_json_as_validation_error(tmp_path: Path) -> None:
    path = tmp_path / "array.json"
    path.write_text("[]", encoding="utf-8")

    with pytest.raises(ValidationError):
        load_config_from_file(CombinedConfig, path)


def test_course_catalog_checks_sections_conflicts_and_preferences() -> None:
    config = minimal_config_data()["config"]
    config["course_catalog"] = ["CS102"]
    config["courses"][0]["conflicts"] = ["CS103"]
    config["faculty"][0]["course_preferences"] = {"CS104": 5}

    with pytest.raises(ValidationError) as exc:
        SchedulerConfig.model_validate(config)

    assert {error["loc"] for error in exc.value.errors()} == {
        ("courses", 0, "course_id"),
        ("courses", 0, "conflicts", 0),
        ("faculty", 0, "course_preferences", "CS104"),
    }


@pytest.mark.parametrize("catalog", [[], ["CS101", "CS101"], ["CS101", " "], ["CS101", " CS102"]])
def test_course_catalog_requires_unique_valid_ids(catalog: list[str]) -> None:
    config = minimal_config_data()["config"]
    config["course_catalog"] = catalog
    with pytest.raises(ValidationError, match="course_catalog"):
        SchedulerConfig.model_validate(config)
