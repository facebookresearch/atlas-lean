# Dagum-Luby: approximating probabilistic inference in Bayesian networks is NP-hard

Approximating a posterior probability in a Bayesian network to within any absolute error below one half is NP-hard, and no randomized polynomial algorithm achieves it unless RP equals NP.

**Theorem (hardness of approximate inference).** Consider Bayesian networks over binary variables with rational conditional probability tables. Unless $\mathrm{P}=\mathrm{NP}$, there is no deterministic polynomial-time algorithm that, given a network, an evidence assignment $E=e$ with $P(E=e)>0$, and a query $X=x$, outputs a number $\hat q$ with $|\hat q-P(X=x\mid E=e)|<1/2$. Unless $\mathrm{RP}=\mathrm{NP}$, there is no randomized polynomial-time algorithm that outputs such a $\hat q$ with probability at least $1/2+\varepsilon$ for a fixed $\varepsilon>0$.

## Expansion

A 3-SAT formula is encoded by a network with clause and conjunction nodes; the posterior of a variable given that all clauses hold separates satisfiable from unsatisfiable instances by more than one half after a bit-by-bit self-reduction. A good expansion adds pages for the SAT-encoding network, the self-reducibility argument, and the randomized variant under RP.

## Depends on

- [Exact Bayesian-network inference is NP-hard](../../probabilistic-graphical-models/exact-bayesian-network-inference-is-np-hard.md)

## Proof depends on

- [Exact Bayesian-network inference is NP-hard](../../probabilistic-graphical-models/exact-bayesian-network-inference-is-np-hard.md)

## Sources

- P. Dagum, M. Luby, *Approximating probabilistic inference in Bayesian belief networks is NP-hard*, Artificial Intelligence 60(1):141-153, 1993. Theorems 1-2. <https://doi.org/10.1016/0004-3702(93)90036-B>
