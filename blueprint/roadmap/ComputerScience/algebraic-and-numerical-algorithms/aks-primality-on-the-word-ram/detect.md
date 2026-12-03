# Perfect-power detector

On a natural number `n`, scan exponents from `n.log2` down to `2`.
Return `true` at the first floor root whose power is exactly `n`, and `false` if none is found
(in particular, if the exponent range is empty). The first cost counts root computations; the
second counts arithmetic and comparison operations, including computing the exponent limit,
setting up the search interval, forming each tested exponent and testing the final power for each
root. When a test fails, it also charges for forming the next exponent.
