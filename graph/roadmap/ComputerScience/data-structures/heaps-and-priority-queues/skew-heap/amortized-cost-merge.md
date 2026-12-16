# Amortized Cost merge

For all trees `t1` and `t2` over a linearly ordered type,
`acost skewAmortized (.merge : PQOp α) [t1, t2] =
(T_merge t1 t2 : ℝ) + (Phi (merge t1 t2) : ℝ) -
((Phi t1 : ℝ) + (Phi t2 : ℝ))`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§19.1, equation (19.1) for a two-argument operation.)
