# Integral of the log fitness in the binary choice model

For a measure `κ` on `ℝ × ℝ` and a
number `c`, it is `∫ log (c * y.1 + (1 - c) * y.2) dκ(y)`. Mathlib's conventions apply:
`Real.log 0 = 0`, `Real.log x = Real.log |x|`, and the integral of a non-integrable function is
`0`.

When `κ` is a probability measure, the law of the offspring numbers `(x_a, x_b)` of the actions `a`
and `b`, `c ∈ [0, 1]` is the probability of action `a`, and the log fitness is integrable (for
example, when the offspring numbers are positive with integrable logarithms), this is the expected
log fitness `E[log (c x_a + (1 - c) x_b)]`.

## Sources

- A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory", iScience 24(8) (2021), 102853, STAR Methods, equations (14) and (18).
