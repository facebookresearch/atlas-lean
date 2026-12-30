# Counting c-splits

For a species matrix with $m\ge 1$ characters and maximum alphabet size $r\ge 1$, the number of distinct c-splits of its row set is at most

$$
m\bigl(2^{r-1}-1\bigr).
$$

This counts partitions, not individual sides. Swapping the sides or choosing a different distinguishing character does not give another copy of the same partition.

## Depends on

- [Species matrices for the bounded-state algorithm](species-matrix.md)
- [Clusters and c-clusters of a species matrix](character-clusters.md)

## Proof depends on

None.

## Sources

- R. Agarwala and D. Fernández-Baca, chapter 4 of R. Agarwala, [*Algorithms for weighted multidimensional search and perfect phylogeny*](https://dr.lib.iastate.edu/handle/20.500.12876/63840), PhD dissertation, Iowa State University (1994), §4.3, p. 64, bound immediately after Definition 3.
