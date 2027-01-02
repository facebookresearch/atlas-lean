# Generator-level lumpability of the ancestral recombination graph to one locus

Let $n$ be the sample size in the [coalescent with recombination on $L$ loci](../two-locus-coalescent/coalescent-with-recombination-ancestral-material.md), with generator $Q_{\mathrm{ARG}}$ on states of ancestral material. Fix a locus $x \in \{1,\dots,L\}$. For a state $s$, let $\Pi_x(s)$ be the partition of the sample by the lineage that carries ancestral material at $x$. Under the reduced convention, read a locus deleted at its most recent common ancestor as having the coarsest sample partition, even in the empty state.

For each sample partition $\pi$, set $\Pi_x(s,\pi) = 1$ if $\Pi_x(s) = \pi$ and $0$ otherwise. Then this matrix intertwines $Q_{\mathrm{ARG}}$ with [the rate matrix $Q_n$ of Kingman's partition-valued coalescent](partition-rate.md):

$$Q_{\mathrm{ARG}}\, \Pi_x = \Pi_x\, Q_n.$$

This is Dynkin's lumpability criterion at the level of generators.

## Depends on

- [Coalescent with recombination: ancestral-material state space and generator](../two-locus-coalescent/coalescent-with-recombination-ancestral-material.md)
- [Set partitions of a labeled sample](sample-partition.md)
- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Rate matrix of Kingman's partition-valued coalescent](partition-rate.md)

## Proof depends on

- [Partition obtained by merging two blocks](is-merge.md)
- [Mergers of two blocks of a partition](card-is-merge.md)
- [Recognizing the one-block partition](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/eq-top-iff-card-parts-eq-one.md)
- [Diagonal of a rate matrix is minus the total jump rate](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/diag-eq.md)

## Expansion

1. At an unresolved locus $x$, the lineages carrying material at $x$ correspond bijectively to the blocks of $\Pi_x(s)$.
2. Every recombination leaves $\Pi_x$ unchanged, as does every coalescence in which at most one lineage carries material at $x$.
3. Each pair of lineages ancestral at $x$ merges its two blocks at rate $1$, including the last two blocks at $x$.
4. For $L = 1$, $\Pi_x$ identifies the reduced state space with the sample partitions, with the empty state corresponding to the coarsest partition.

## Sources

- R. C. Griffiths and P. Marjoram, An ancestral recombination graph, in *Progress in Population Genetics and Human Evolution*, IMA Vol. Math. Appl. 87, Springer (1997), 257–270, <https://research.monash.edu/en/publications/an-ancestral-recombination-graph/> (marginal trees).
