# A del Min

For every tree `t` over a linearly ordered type, with no heap
hypothesis,
`(T_delMin t : ℝ) + (Phi (delMin t) : ℝ) - (Phi t : ℝ) ≤
3 * Real.logb 2 (size1 t + 2) + 1`. Here `delMin` is raw root
removal; the root is a minimum under `heap t`, but not in general.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `a_del_min`.)
