# Wang-Zhang-Zhang theorem: constructing a perfect phylogenetic network with the minimum number of recombinations is NP-hard

Deciding whether a set of binary sequences can be explained by a phylogenetic network with at most $k$ recombination nodes under infinite sites is NP-complete, so minimising recombinations is NP-hard.

Let $M$ be a binary matrix whose rows are sequences and whose columns are sites, under the infinite-sites model in which each site mutates exactly once on the network. A perfect phylogenetic network for $M$ is a rooted directed acyclic graph with tree nodes and recombination nodes (each with two parents and a crossover point) whose leaves are labelled by the rows of $M$ and in which every site is explained by one mutation.

**Theorem (Wang, Zhang and Zhang, 2001).** The decision problem

$$
\text{given } (M, k): \text{ is there a perfect phylogenetic network for } M \text{ with at most } k \text{ recombination nodes?}
$$

is NP-complete. Hence computing the minimum number of recombination events needed to explain the data is NP-hard, and no polynomial-time algorithm exists for it unless $\mathrm P = \mathrm{NP}$.

## Depends on

- [Four-gamete condition for two sites](../../hudson-kaplan-bound-on-recombination-events/four-gametes.md)
- [Perfect phylogeny and the four-gamete condition](../../../phylogenetics/splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/exists-perfect-phylogeny-iff.md)

## Proof depends on

- [Characterization of site pairs failing the four-gamete test](../../hudson-kaplan-bound-on-recombination-events/not-four-gametes-iff.md)
- [Hudson and Kaplan's $R_m$](../../hudson-kaplan-bound-on-recombination-events/rm.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Perfect phylogenies, the four-gamete condition and perfect phylogenetic networks with recombination nodes.
2. Polynomial-time reduction from a known NP-complete problem to the recombination decision problem.
3. Membership in NP and consequences for exact and approximate computation of the minimum number of recombinations.

## Sources

- [Wang, Zhang and Zhang, *Perfect Phylogenetic Networks with Recombination*, Journal of Computational Biology (2001)](https://doi.org/10.1089/106652701300099119)
