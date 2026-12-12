# Gap Heuristic le path Cost

Admissibility (§2.2, Lemma 1): for any completion `p` from `(v,i)` of a length-`m` query
in `G` with decidable vertex equality, if `a ≤ p.graphSteps ≤ b` when `v ≠ G.sink`, then the
heuristic never exceeds `p.pathCost c`. Match cost is zero and both penalties are nonnegative
in an ordered semiring, in particular in `ℝ`.
