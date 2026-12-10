# The table algorithm computes the subset formula over every field

For every field `K` and
every table `t : Finset (Fin n) → K`, `(shapleyTable t).ret = List.ofFn (tableShapley t)`. When
`(n.factorial : K) = 0`, `tableWeight K n s = 0` by `x / 0 = 0`; for the genuine Shapley value on
real games (characteristic zero), see `shapleyTable_ret_real`.
