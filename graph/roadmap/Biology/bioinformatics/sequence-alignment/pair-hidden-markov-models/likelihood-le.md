# Criteria under close parameters

If `h'` is within the factors `exp ηs` (start) and
`exp η` (other weights) of `h` from above (`LeExp ηs η h h'`), both models have nonnegative
weights, and `0 ≤ ηs`, `0 ≤ η`, then for all sequences `xs`, `ys`,
`h'.likelihood xs ys ≤ exp (ηs + 2 * (xs.length + ys.length) * η) * h.likelihood xs ys`.
