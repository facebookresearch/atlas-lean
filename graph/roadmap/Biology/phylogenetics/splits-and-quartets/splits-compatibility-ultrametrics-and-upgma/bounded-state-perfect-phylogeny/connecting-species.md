# Connecting species and types of splits

Let $\{G,G'\}$ be a split of the row set $S$ of a species matrix. A species $s\in G$ is a **connecting species** for this split if both $G\setminus\{s\}$ and $G'$ are nonempty and, in each common character $c$, the state $s_c$ is the unique state shared by $G$ and $G'$. The same test applies with the roles of the two sides exchanged.

The split has **type I** if it has a connecting species on either side and **type II** otherwise. If there are no common characters, only the size conditions apply to a candidate on its side.

## Depends on

- [Species matrices for the bounded-state algorithm](species-matrix.md)
- [Clusters and c-clusters of a species matrix](character-clusters.md)

## Proof depends on

None.

## Sources

- R. Agarwala and D. Fernández-Baca, chapter 4 of R. Agarwala, [*Algorithms for weighted multidimensional search and perfect phylogeny*](https://dr.lib.iastate.edu/handle/20.500.12876/63840), PhD dissertation, Iowa State University (1994), §4.3, p. 65, Definition 4 and the test following it.
