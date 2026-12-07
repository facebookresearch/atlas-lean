# Properties of the explicit growth-optimal choices

Let `μ` be a probability measure on `Ω`,
`S : Ω → 𝒮` the observed information, measurable, and `xa, xb : Ω → ℝ` the offspring numbers of the
actions `a` and `b`, measurable, positive almost everywhere and with integrable logarithms, and let
`κ s` be the conditional law `condDistrib` of `(xa, xb)` given `S = s`. For `μ.map S`-almost
every `s`, the maximizers over `[0, 1]` of `logFitnessIntegral (κ s)` form the set
`growthOptimalChoices (κ s)`; this set is nonempty; it has at most one point when
`κ s {y | y.1 ≠ y.2} ≠ 0`; and the conditions of its cases `{1}` and `{0}`, `E[x_b / x_a | s] < 1`
and `E[x_a / x_b | s] < 1` (lower integrals against `κ s`), never hold together.

Source of the first clause: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian
heuristics and finite memory", iScience 24(8) (2021), 102853, equations (2) and (3) and STAR
Methods, Proposition 2 and equations (18)–(20), with a "solution to" equation (20) in the middle
case; here the middle case is the set of the roots. Derived here, not the source's: the other
three clauses. The source does not state that a solution of equation (20) exists, when it is
unique, or that the other two cases exclude each other.
