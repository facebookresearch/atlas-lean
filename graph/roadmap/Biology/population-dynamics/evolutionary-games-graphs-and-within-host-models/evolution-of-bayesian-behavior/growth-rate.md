# Growth rate of a behavior in the binary choice model

For a measure `μ` on `Ω` and functions
`S : Ω → 𝒮`, `xa xb : Ω → ℝ` and `f : 𝒮 → ℝ`, the growth rate is
`∫ log (f (S ω) * xa ω + (1 - f (S ω)) * xb ω) dμ(ω)`. Mathlib's conventions apply:
`Real.log 0 = 0`, `Real.log x = Real.log |x|`, and the integral of a non-integrable function is
`0`.

When `μ` is a probability measure, `S` is the observed information, `xa` and `xb` are the offspring
numbers of the actions `a` and `b`, `f`, with values in `[0, 1]`, gives the probability of action
`a` for each information, and the log fitness is integrable (for example, when the offspring
numbers are positive with integrable logarithms), this is the expected log fitness
`α(f) = E[log (f(S) x_a + (1 - f(S)) x_b)]`.

## Sources

- A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory", iScience 24(8) (2021), 102853, equations (1) and (13).
