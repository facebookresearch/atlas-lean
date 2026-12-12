# Dual feasibility of the 8-row displayed LP, column by column

With `U_L = y 0 - y 1` and
`U_H = y 2 - y 3`, a real vector `y` is dual-feasible if and only if `y ≥ 0` (every coordinate),
`U_L ≥ 0` and `U_H ≥ 0` (keep columns), `U_L - y 4 + 3 y 6 - y 7 ≥ 0` (low sell column),
`U_H - 3 y 5 - 3 y 6 + y 7 ≥ 0` (high sell column), and the two charge equalities
`y 4 - y 6 + y 7 = 1 / 2` and `y 5 + y 6 - y 7 = 1 / 2`. Each equality combines the inequalities
of the positive and negative part of one charge.
