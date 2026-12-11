# Constant behaviors over generations that are not identically distributed

Let `P` be a
probability measure on `Ω`, and let `ya t, yb t : Ω → ℝ` be the offspring numbers of the actions
`a` and `b` in generation `t`, measurable, positive almost surely, and with `log (ya t)` and
`log (yb t)` integrable. For `N ≥ 1`, let the time-averaged law `ν_N` be the average over
`t < N` of the laws of `(ya t, yb t)`. Then the lower integrals against `ν_N` are the time averages
of those against the laws of the generations, and the constant behaviors `c ∈ [0, 1]` maximizing
the time-averaged expected log fitness `(1 / N) ∑_{t < N} E[log (c ya t + (1 - c) yb t)]` form the
nonempty set `growthOptimalChoices ν_N`.

Derived here, not the source's: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian
heuristics and finite memory", iScience 24(8) (2021), 102853, STAR Methods, Proposition 3 and
equations (26)–(28), state the growth-optimal constant behavior for the limits of the time averages
of α-mixing states; here each horizon `N` has its own time averages.
