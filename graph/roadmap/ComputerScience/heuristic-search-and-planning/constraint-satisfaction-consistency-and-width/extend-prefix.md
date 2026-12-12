# Relational one-step extension

If the Boolean full marginal of `P`'s
compiled factors is one, then for any elimination order, variable `v`, and
total assignment `x` satisfying each stored bucket strictly below `v`'s
rank, some `y` in the domain of `v` makes `Function.update x v y` satisfy
every stored bucket of rank at most that of `v`. Source: Dechter (1999),
Theorem 1 (p. 46), for backtrack-freeness.
