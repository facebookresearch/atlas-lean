# One-stage biased randomized response

Report the true bit `x` with probability `p`
and its negation otherwise, as a measure on `Bool`. The weights are totalized through
`ENNReal.ofReal`, so the formula is defined for every real `p`; it is a probability
measure for `0 ≤ p ≤ 1`.
