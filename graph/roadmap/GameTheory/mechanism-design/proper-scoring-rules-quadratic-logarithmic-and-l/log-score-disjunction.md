# Log Score disjunction

P3: log-score disjunction. For probability distributions `p` and `q` on the same finite
outcome set with `q ≠ p`, either `q` misses part of the support of `p`, that is `0 < p i` and
`q i = 0` for some outcome `i`, or the expected log score of reporting `q` is strictly below
that of truthful reporting: `∑ i, p i * Real.log (q i) < ∑ i, p i * Real.log (p i)`.
