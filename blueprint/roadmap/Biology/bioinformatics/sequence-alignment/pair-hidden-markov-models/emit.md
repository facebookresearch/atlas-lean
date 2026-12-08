# Emit

The emission weight of a column after the previous column `p` (`none` before the first
column): `matchEmit p a b` for `(a, b)`, `emitX a` for `(a, -)`, `emitY b` for `(-, b)`, and `0`
for the invalid column with two gaps.
