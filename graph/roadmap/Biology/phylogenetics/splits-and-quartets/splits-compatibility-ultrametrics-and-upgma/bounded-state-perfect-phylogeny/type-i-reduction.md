# Reduction at a type I c-split

Let $S$ be the row set of a species matrix, $\{G_1,G_2\}$ a type I c-split of $S$, and $s$ a connecting species for that split. Then $S$ has a perfect phylogeny on state vectors if and only if both $G_1\cup\{s\}$ and $G_2\cup\{s\}$ have such phylogenies. Each subproblem keeps the characters and the states observed in its own rows. To combine solutions, identify their vertices for $s$.

## Depends on

- [Species matrices for the bounded-state algorithm](species-matrix.md)
- [Perfect phylogeny on state vectors](vector-perfect-phylogeny.md)
- [Clusters and c-clusters of a species matrix](character-clusters.md)
- [Connecting species and types of splits](connecting-species.md)

## Proof depends on

- [Restricting a perfect phylogeny to subsets of the species](species-restriction.md)

## Sources

- R. Agarwala and D. Fernández-Baca, chapter 4 of R. Agarwala, [*Algorithms for weighted multidimensional search and perfect phylogeny*](https://dr.lib.iastate.edu/handle/20.500.12876/63840), PhD dissertation, Iowa State University (1994), §4.2, p. 61, state convention; §4.3, p. 65, reduction before Lemma 9; §4.6, p. 73, first paragraph.
