# Commitment and opening probability

For a fixed mask `R`, bit `b`, and generator from `n`
bits to `3 * n` bits, the pair `(c, s)` has probability `1 / 2^n` if `c` is the value for seed `s`
(`G s` on `false`, `G s` XOR `R` on `true`), and probability zero otherwise.
