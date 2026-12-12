# A merge

For all trees `t1` and `t2` over a linearly ordered type, with no
heap or worst-case-height hypothesis,
`(T_merge t1 t2 : ℝ) + (Phi (merge t1 t2) : ℝ) - (Phi t1 : ℝ) -
(Phi t2 : ℝ) ≤ 3 * Real.logb 2 (size1 t1 + size1 t2) + 1`.
Here `T_merge` is the recursive-equation count of `merge`, not
wall-clock runtime or a persistent-reuse cost.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `a_merge`.)
