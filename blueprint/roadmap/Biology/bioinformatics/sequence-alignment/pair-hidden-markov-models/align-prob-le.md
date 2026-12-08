# Joint weights under close parameters

If `h'` is within the factors `exp ηs` (start)
and `exp η` (other weights) of `h` from above (`LeExp ηs η h h'`), both models have nonnegative
weights, and `0 ≤ ηs`, `0 ≤ η`, then for every list of columns `A`,
`h'.alignProb A ≤ exp (ηs + 2 * A.length * η) * h.alignProb A`.
