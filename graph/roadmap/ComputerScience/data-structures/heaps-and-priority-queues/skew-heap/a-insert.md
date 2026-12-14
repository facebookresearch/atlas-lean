# A insert

For every label `a` and tree `t` over a linearly ordered type,
with no heap hypothesis,
`(T_insert a t : ℝ) + (Phi (insert a t) : ℝ) - (Phi t : ℝ) ≤
3 * Real.logb 2 (size1 t + 2) + 1`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `a_insert`.)
