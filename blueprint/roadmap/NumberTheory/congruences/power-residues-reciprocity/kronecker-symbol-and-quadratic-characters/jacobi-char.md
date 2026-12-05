# The Jacobi symbol `(a/·)` as a Dirichlet character modulo `4|a|`

For an integer `a`,
`jacobiChar a` is the Dirichlet character modulo `4 * a.natAbs`, with values in `ℤ`, that sends
the class of a natural number `n` prime to `4|a|` to the Jacobi symbol `jacobiSym a n` (well
defined by `jacobiSym.mod_right`) and every class not prime to `4|a|` to `0`. Its value at every
odd natural number `n` is `jacobiSym a n` (`jacobiChar_natCast`). For `a ≠ 0` it is even,
`jacobiChar a (-1) = 1`, when `0 < a`, and odd, `jacobiChar a (-1) = -1`, when `a < 0`
(`jacobiChar_neg_one`). For `a = 0` the modulus is `0`, and `jacobiChar 0` sends `1` and `-1` to
`1` and every other integer to `0`.
