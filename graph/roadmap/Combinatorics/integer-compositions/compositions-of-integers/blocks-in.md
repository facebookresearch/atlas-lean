# Blocks within a set of points

For a set `B` of points and a set `G` of cuts,
`blocksIn B G` is the set of blocks into which the cuts of `G` cut `B`: the parts of Mathlib's
finpartition `Finpartition.ofSetSetoid (uncutSetoid G) B`. The block of each point `i ∈ B` is
made of the points of `B` that no cut of `G` separates from `i`.
