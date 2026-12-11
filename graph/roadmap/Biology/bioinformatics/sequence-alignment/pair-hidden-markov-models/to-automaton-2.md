# To Automaton

The model as an alignment automaton whose control state is the previous column (`none` at
the beginning): reading the column `c` after `p` has weight
`stepWeight p (colState c) * emit p c` and moves to `some c`, and every final weight is `1`.
