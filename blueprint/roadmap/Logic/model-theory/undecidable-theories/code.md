# Code

The code of a scalar term is `Nat.pair t c`, with tag `t = 0, …, 5` in constructor order
and `c` equal to `i` for `scalar i`, `Encodable.encode q` for `rat q` (the standard encoding of
reduced rationals, not an encoding of arbitrary real numbers), `a.code` for `neg a`,
`Nat.pair a.code b.code` for `plus a b` and `times a b`, and `Nat.pair i j` for
`distance i j`.
