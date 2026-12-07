# Run cases for observational determinism

The property tests two finite runs,
a finite run against an infinite run in either order, and two infinite runs. In each case both
runs start in `entry`, the ordered pair of first configurations satisfies `lowConfig`, and the
traces are compared at each location with their respective bounds.
