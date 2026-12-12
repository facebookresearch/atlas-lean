# Odds

Odds formula for the binary document `x` over the finite feature universe `α`
(`[Fintype α]`): `prior * relLik x / ((1 - prior) * nonrelLik x)`. The posterior odds of
relevance by Bayes' rule when the parameters lie in `[0, 1]` and the nonrelevant mass
`(1 - prior) * nonrelLik x` is positive. If that mass is zero, the posterior odds are infinite
or undefined, whereas Lean's total division returns `0`.
