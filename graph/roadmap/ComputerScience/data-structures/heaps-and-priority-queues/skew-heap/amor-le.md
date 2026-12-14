# Amor le

For all trees `t1` and `t2` over a linearly ordered type, with no
heap hypothesis,
`(T_merge t1 t2 : ℤ) + Phi (merge t1 t2) - Phi t1 - Phi t2 ≤
(lrh (merge t1 t2) : ℤ) + (rlh t1 : ℤ) + (rlh t2 : ℤ) + 1`.
Here `T_merge` is the recursive-equation count of `merge`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, `amor_le`; T. Nipkow (ed.), *Functional
Data Structures and Algorithms*, 2025, Lemma 22.1.)
