# Digit decomposition without a carry for shifted sums

Let `a` be an integer sequence
with `a 0 = 1` whose values multiply modulo the prime `p` when a base-`p` digit is appended.
Form `n` by
appending `m < p`, a block of `k` digits `p - 1`, and a last digit `d` to `q`. If `d + h < p`,
then the sum with weights `c` over the shifts from `0` through `h` is congruent to the same sum
at `d` times the prefix factor. The factor is the value at `(n - d) / p`, or equivalently
`a q * a m * a (p - 1) ^ k` modulo `p`.
