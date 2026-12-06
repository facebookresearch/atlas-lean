# Subst Mult

Divide the coefficient `k` of `x` in a literal by `m`, as the integer quotient
`k / m` of Lean's division on `ℤ` (so `k / 0 = 0`), leaving the rest of the
literal unchanged. When `m` is positive and divides `k`, this replaces `m * x` by
`x`: the result holds at `m * x` exactly when the literal holds at `x` (not proved
here). For any other `m` the quotient is rounded and the substitution need not be
exact.
