# Posterior

Posterior formula for the binary document `x` over the finite feature universe `α`
(`[Fintype α]`): `prior * relLik x / (prior * relLik x + (1 - prior) * nonrelLik x)`.
The posterior probability of relevance by Bayes' rule when the parameters lie in `[0, 1]`
and the total mass `prior * relLik x + (1 - prior) * nonrelLik x` is positive.
