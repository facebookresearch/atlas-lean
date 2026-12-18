# Growth optimality is conditional maximization for almost every information

Let `μ` be a
probability measure on `Ω`, `S : Ω → 𝒮` the observed information, measurable, and
`xa, xb : Ω → ℝ` the offspring numbers of the actions `a` and `b`, measurable, positive almost
everywhere and with integrable logarithms. A measurable `f : 𝒮 → ℝ` with values in `[0, 1]`
satisfies `α(g) ≤ α(f)` for every such `g` (`growthRate` under `μ`) if and only if, for
`μ.map S`-almost every `s`, `f s` maximizes over `[0, 1]` the conditional expected log fitness
`logFitnessIntegral (κ s)`, where `κ s` is the conditional law `condDistrib` of `(xa, xb)` given
`S = s`.

Derived here, not the source's: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian
heuristics and finite memory", iScience 24(8) (2021), 102853, STAR Methods, the text before
Proposition 2 and Proposition 2, state the conditional maximization for every value of the
information; changing a behavior on a set of information values of probability `0` leaves its growth
rate unchanged, and the equivalence holds with almost every value.
