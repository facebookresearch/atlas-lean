# Skeleton fixture

A Mathlib-free Lean project. `tests/test_lake_artifact_audit.py` copies it to a
temporary directory and builds it there, so the fixture itself is never
modified, and `tests/test_lean_sources.py` scans its sources. Its
`lean-toolchain` is the one the real-Lean CI jobs install and the one
`tests/conftest.py`'s real-Lean gate checks for; other real-Lean tests copy or
read it.
