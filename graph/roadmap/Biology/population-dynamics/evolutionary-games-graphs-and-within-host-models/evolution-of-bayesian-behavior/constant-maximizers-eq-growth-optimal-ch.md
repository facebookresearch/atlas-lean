# Growth-optimal constant behaviors

Let `μ` be a probability measure on `Ω`, `S : Ω → 𝒮` the
observed information and `xa, xb : Ω → ℝ` the offspring numbers of the actions `a` and `b`,
measurable, positive almost everywhere and with integrable logarithms. The constants `c ∈ [0, 1]`
maximizing over `[0, 1]` the growth rate `α(c)` of the constant behavior `c` (`growthRate` under
`μ`) form the set `growthOptimalChoices` of the law of `(xa, xb)` under `μ`: `{1}` if
`E[x_b / x_a] < 1`, otherwise `{0}` if `E[x_a / x_b] < 1`, and otherwise the roots `c ∈ [0, 1]` of
`E[(x_a - x_b) / (c x_a + (1 - c) x_b)] = 0`.

## Sources

- T. J. Brennan and A. W. Lo, "The origin of behavior", Quarterly Journal of Finance 1(1) (2011), 55–108, as stated in A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory", iScience 24(8) (2021), 102853, STAR Methods, Proposition 1 and equations (14)–(16), which introduces it as "the following result (Brennan and Lo, 2011)", for the stationary environments of its Assumptions 1–4 and with a "solution to" equation (16) in the middle case. Here the expectation is taken under one law of the offspring numbers, whose logarithms are integrable, and the middle case is the set of the roots.
