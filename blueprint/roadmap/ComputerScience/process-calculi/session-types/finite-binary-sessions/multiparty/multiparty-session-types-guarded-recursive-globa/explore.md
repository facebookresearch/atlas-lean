# Explore

Explore the pairs of nodes reachable from a worklist by common observations, checking
each pair once; `false` on a head mismatch, or if `fuel` runs out before the worklist does.
Pairs already in `seen` are trusted and skipped without a check. Every step, a skip included,
uses one unit of fuel, and returning `true` at the empty worklist needs one more unit, so an
empty worklist with fuel `0` gives `false`. `treeEqB` starts with no pair in `seen`.
