# Rational value of binary64 normalization

If the absolute value of $m2^e$ lies
between $2^{-1022}$ and $(2^{53}-1)2^{971}$, inclusive, normalizing the signed integer
mantissa `m` at exponent `e` and packing the result gives a finite binary64 value
representing `fl 53` of $m2^e$. The bounds exclude zero, so any zero sign `zs` works.
