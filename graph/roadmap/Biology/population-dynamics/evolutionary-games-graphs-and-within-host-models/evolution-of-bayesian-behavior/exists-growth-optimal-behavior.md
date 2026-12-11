# A growth-optimal behavior exists

Let `μ` be a probability measure on `Ω`, `S : Ω → 𝒮` the
observed information, measurable, and `xa, xb : Ω → ℝ` the offspring numbers of the actions `a`
and `b`, measurable, positive almost everywhere and with integrable logarithms. Some measurable
`f : 𝒮 → ℝ` with values in `[0, 1]` satisfies `α(g) ≤ α(f)` for every such `g` (`growthRate`
under `μ`).

Derived here, not the source's: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian
heuristics and finite memory", iScience 24(8) (2021), 102853, STAR Methods, Proposition 2, describe
the growth-optimal behavior without proving that a measurable one exists; here it is the supremum
of the rationals `c ∈ (0, 1)` at which the conditional expectation of
`(x_a - x_b) / (c x_a + (1 - c) x_b)` is positive, or `0` if there is none.
