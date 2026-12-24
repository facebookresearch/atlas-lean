# The unreduced finite-locus ARG and the reduction map

Let the loci carry breakpoint rates $\rho_i \ge 0$ with $\rho = \sum_i \rho_i$. A marked state is a finite set of whole-chromosome lineages, each with a mark of ancestral material at every locus (possibly empty) and marks recording the events of its history. Each lineage recombines at total rate $\rho/2$, at breakpoint $i$ with probability $\rho_i/\rho$, and each pair of lineages coalesces at rate $1$.

1. The process exists as the [minimal continuous-time Markov chain on a countable state space](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md). It does not explode, by domination, and its number of lineages is exactly [the ancestral line count with recombination](lineage-count-birth-death-chain-rho-0-positive-r.md), positive recurrent for $\rho > 0$ and absorbed at $1$ for $\rho = 0$.
2. The reduction map deletes the material at loci that have reached their most recent common ancestor and then the lineages left with no material. Applied pathwise, it gives the reduced [coalescent with recombination](coalescent-with-recombination-ancestral-material.md). It uses the marks, not only the number of lineages.

## Depends on

- [Coalescent with recombination: ancestral-material state space and generator](coalescent-with-recombination-ancestral-material.md)
- [Minimal CTMC on a countable state space](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Input law of a minimal CTMC](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/has-minimal-ctmcinput-law.md)
- [Path of a minimal CTMC](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/minimal-ctmcpath.md)
- [Explosion time of a minimal CTMC](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/minimal-ctmcexplosion-time.md)
- [The ancestral line count with recombination is positive recurrent](lineage-count-birth-death-chain-rho-0-positive-r.md)

## Proof depends on

- [Grouped event rates](../../../Probability/markov-chains/jump-hold-chains/hold-rate-mul-jump-pmf-to-real-of-total.md)
- [Non-explosion criteria for countable-state chains](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/non-explosion-criteria-and-kolmogorov-equations.md)
- [Finite-dimensional distributions of a finite-state CTMC](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Testing equality of process laws on finite time sets](../../../Probability/stochastic-processes/finite-dimensional-marginals-determine-the-proce/testing-equality-on-finite-time-sets.md)
- [Two-locus ancestral process for $n$ sequences](two-locus-ancestral-process-for-n-sequences.md)
- [States of the two-locus ancestral process](two-locus-state.md)
- [Rate matrix of the two-locus coalescent](two-locus-rate.md)

## Expansion

1. Construction and non-explosion of the marked chain and identification of its line count with the ancestral birth–death chain.
2. The pathwise reduction map and equality in law between the resulting path and the reduced ancestral-material process.
3. For two sequences at two loci, equality in law between the six-state projection of the reduced marked chain and the two-locus coalescent.

## Sources

- R. C. Griffiths and P. Marjoram, An ancestral recombination graph, in *Progress in Population Genetics and Human Evolution*, IMA Vol. Math. Appl. 87, Springer (1997), 257–270, <https://research.monash.edu/en/publications/an-ancestral-recombination-graph/> (the ancestral recombination graph and the grand most recent common ancestor).
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>, Chapter 3.
