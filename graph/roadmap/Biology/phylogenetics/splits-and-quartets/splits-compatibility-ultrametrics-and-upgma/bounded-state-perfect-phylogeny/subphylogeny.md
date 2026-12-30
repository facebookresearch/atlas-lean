# Subphylogeny of a cluster

Let $G$ be a cluster in the row set $S$ of a species matrix. A **subphylogeny** for $G$ is a perfect phylogeny on state vectors for the rows of $G$ with a designated vertex $x$, its **connection**, satisfying the following tests in each character $c$:

- If $G$ and $S\setminus G$ share a state at $c$, then $x_c$ is that unique shared state.
- If they share none, $x_c$ must occur in column $c$ of a row of $G$.

The first test alone defines compatibility of a vector with the cluster. Both tests refer to the split in the full matrix, even though the tree is for $G$.

## Depends on

- [Species matrices for the bounded-state algorithm](species-matrix.md)
- [Perfect phylogeny on state vectors](vector-perfect-phylogeny.md)
- [Clusters and c-clusters of a species matrix](character-clusters.md)

## Proof depends on

None.

## Sources

- R. Agarwala and D. Fernández-Baca, chapter 4 of R. Agarwala, [*Algorithms for weighted multidimensional search and perfect phylogeny*](https://dr.lib.iastate.edu/handle/20.500.12876/63840), PhD dissertation, Iowa State University (1994), §4.4, Definitions 5 and 6, pp. 66–67.
