"""Unit tests for solver-independent problem normalization."""

import pytest
from pydantic import ValidationError

from scheduler import CombinedConfig
from scheduler.problem import SchedulingProblem
from tests.scenario_builders import config_from, minimal_config_data, no_lab_config_data


def test_problem_normalizes_null_faculty_from_preferences(
    minimal_combined_config: CombinedConfig,
) -> None:
    config = minimal_combined_config.model_copy(deep=True)
    config.config.courses[0].faculty = None
    config.config.faculty[0].course_preferences = {"CS101": 7}

    problem = SchedulingProblem.from_config(config)

    assert problem.courses[0].faculties == ["F1"]
    assert problem.course_faculty_origins["CS101.01"] == "derived_from_preferences"
    assert problem.course_policies["CS101.01"].faculties == ("F1",)
    assert problem.course_policies["CS101.01"].faculty_origin == "derived_from_preferences"


def test_problem_normalizes_alternate_faculty() -> None:
    data = minimal_config_data()
    data["config"]["faculty"].append(
        {
            "name": "F2",
            "maximum_credits": 0,
            "minimum_credits": 0,
            "unique_course_limit": 1,
            "times": {"MON": ["08:00-20:00"], "WED": ["08:00-20:00"]},
        }
    )
    data["config"]["courses"][0]["alternate_faculty"] = ["F2"]

    problem = SchedulingProblem.from_config(config_from(data))

    assert problem.courses[0].alternate_faculty == ["F2"]
    assert problem.course_policies["CS101.01"].alternate_faculty == ("F2",)


def test_problem_caches_compatible_slot_domains(
    minimal_combined_config: CombinedConfig,
) -> None:
    problem = SchedulingProblem.from_config(minimal_combined_config)
    course = problem.courses[0]

    first = problem.compatible_slots(course)
    second = problem.compatible_slots(course)

    assert first is second
    assert first
    assert all(slot.has_lab() for slot in first)
    assert len(problem.configuration_fingerprint()) == 64


def test_problem_builds_separate_credit_ranges_and_source_paths() -> None:
    data = minimal_config_data()
    data["config"]["courses"].append(
        {
            "course_id": "CS102",
            "credits": 3,
            "capacity": 30,
            "room": ["R1"],
            "lab": [],
            "conflicts": [],
            "faculty": ["F1"],
        }
    )
    data["config"]["faculty"][0].update({"maximum_credits": 7, "unique_course_limit": 2})
    data["time_slot_config"]["classes"].append(
        {
            "credits": 3,
            "meetings": [{"day": "TUE", "duration": 75, "lab": False}],
            "start_time": "09:00",
        }
    )

    problem = SchedulingProblem.from_config(config_from(data))

    assert set(problem.slot_ranges) == {3, 4}
    assert problem.course_policies["CS102.01"].config_path == "/config/courses/1"
    assert problem.faculty_policies["F1"].config_path == "/config/faculty/0"
    assert [item.day.name for item in problem.faculty_policies["F1"].availability] == [
        "MON",
        "TUE",
        "WED",
        "THU",
        "FRI",
    ]


def test_problem_separates_lab_and_no_lab_domains_for_same_credits() -> None:
    data = minimal_config_data()
    data["config"]["courses"].append(
        {
            "course_id": "CS102",
            "credits": 4,
            "capacity": 30,
            "room": ["R1"],
            "lab": [],
            "conflicts": [],
            "faculty": ["F1"],
        }
    )
    data["config"]["faculty"][0].update({"maximum_credits": 8, "unique_course_limit": 2})
    data["time_slot_config"]["classes"].append(
        {
            "credits": 4,
            "meetings": [
                {"day": "TUE", "duration": 110, "lab": False},
                {"day": "THU", "duration": 110, "lab": False},
            ],
            "start_time": "10:00",
        }
    )

    # An explicit lecture pattern can duplicate a lab pattern's lecture times.
    data["time_slot_config"]["classes"].append(
        {
            "credits": 4,
            "meetings": [{"day": "MON", "duration": 110}, {"day": "WED", "duration": 110}],
            "start_time": "10:00",
        }
    )
    problem = SchedulingProblem.from_config(config_from(data))
    lab_slots = problem.compatible_slots(problem.courses[0])
    lecture_slots = problem.compatible_slots(problem.courses[1])

    assert lab_slots and lecture_slots
    assert all(slot.has_lab() for slot in lab_slots)
    assert all(not slot.has_lab() for slot in lecture_slots)
    assert set(lab_slots).isdisjoint(lecture_slots)
    assert all(slot.model_copy(update={"lab_index": None}) in lecture_slots for slot in lab_slots)
    assert len(lecture_slots) == len(lab_slots) + 1


def test_problem_supports_globally_empty_labs_and_snapshots_preferences() -> None:
    config = config_from(no_lab_config_data())
    config.config.faculty[0].course_preferences = {"CS101": 8}
    problem = SchedulingProblem.from_config(config)

    config.config.faculty[0].course_preferences["CS101"] = 1

    assert problem.labs == []
    assert problem.faculty_policies["F1"].course_preferences == {"CS101": 8}
    assert all(not slot.has_lab() for slot in problem.compatible_slots(problem.courses[0]))


def test_problem_snapshots_the_complete_input_configuration() -> None:
    config = config_from(minimal_config_data())
    problem = SchedulingProblem.from_config(config)
    fingerprint = problem.configuration_fingerprint()

    config.config.courses[0].capacity = 1
    config.config.rooms[0].capacity = 1

    assert problem.courses[0].capacity == 30
    assert problem.room_policies["R1"].capacity == 30
    assert problem.configuration_fingerprint() == fingerprint


def test_problem_revalidates_nested_container_mutations() -> None:
    config = config_from(minimal_config_data())
    config.config.courses.clear()

    with pytest.raises(ValidationError):
        SchedulingProblem.from_config(config)


def test_problem_normalizes_resource_and_section_capacities() -> None:
    data = minimal_config_data()
    data["config"]["rooms"][0]["capacity"] = 44
    data["config"]["labs"][0]["capacity"] = 32
    data["config"]["courses"][0]["capacity"] = 28

    problem = SchedulingProblem.from_config(config_from(data))

    assert problem.rooms == ["R1"]
    assert problem.labs == ["L1"]
    assert problem.room_policies["R1"].capacity == 44
    assert problem.room_policies["R1"].config_path == "/config/rooms/0"
    assert problem.lab_policies["L1"].capacity == 32
    assert problem.courses[0].capacity == 28
    assert problem.course_policies["CS101.01"].capacity == 28


def test_repeated_sections_keep_distinct_capacities() -> None:
    data = minimal_config_data()
    second = dict(data["config"]["courses"][0])
    second["capacity"] = 20
    data["config"]["courses"][0]["capacity"] = 30
    data["config"]["courses"].append(second)
    data["config"]["faculty"][0].update({"maximum_credits": 8})

    problem = SchedulingProblem.from_config(config_from(data))

    assert [course.capacity for course in problem.courses] == [30, 20]
    assert problem.course_policies["CS101.01"].capacity == 30
    assert problem.course_policies["CS101.02"].capacity == 20
