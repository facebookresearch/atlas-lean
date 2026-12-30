# Polynomial-time construction for bounded character states

There is a dynamic programming algorithm that takes an $n\times m$ species matrix with distinct rows $S$ and every allowed state observed in its column. It reports failure exactly when $S$ has no perfect phylogeny on state vectors and otherwise returns one. With $r$ the largest number of states in a column, the worst-case running time is

$$
O\bigl(2^{3r}(nm^3+m^4)\bigr).
$$

For each fixed bound on $r$ this is polynomial in the number $n$ of species and the number $m$ of characters. Neither $n$ nor $m$ is fixed.

## Expansion

1. Specify PHYLOGENY on one row and the recursive calls at a type I c-split (§4.6, p. 73).
2. In the absence of such a c-split, process c-clusters by increasing size through $n-1$, recording each successful subphylogeny and its connection. For a chosen row $s$, the final test uses the entry for $S\setminus\{s\}$ and attaches $s$ at its connection on success (§4.6, P1–P3). Check the scope of the table argument: §4.4 opens with an assumption about all splits, whereas §4.6 tests c-splits. A justification for passing between these hypotheses is still needed.
3. Separate correctness (§4.6, Theorem 7) from the cost analysis (§4.6, pp. 74–75). Give the matrix operations a cost model and account for split generation, recursive calls, table construction and tree output in that same model.

## Depends on

- [Species matrices for the bounded-state algorithm](species-matrix.md)
- [Perfect phylogeny on state vectors](vector-perfect-phylogeny.md)

## Proof depends on

- [Clusters and c-clusters of a species matrix](character-clusters.md)
- [Counting c-splits](c-split-bound.md)
- [Connecting species and types of splits](connecting-species.md)
- [Reduction at a type I c-split](type-i-reduction.md)
- [When every observed species must be a leaf](type-ii-leaves.md)
- [Subphylogeny of a cluster](subphylogeny.md)
- [A split criterion for perfect phylogeny](subphylogeny-split.md)
- [Building one subphylogeny from smaller entries](subphylogeny-step.md)

## Sources

- R. Agarwala and D. Fernández-Baca, chapter 4 of R. Agarwala, [*Algorithms for weighted multidimensional search and perfect phylogeny*](https://dr.lib.iastate.edu/handle/20.500.12876/63840), PhD dissertation, Iowa State University (1994), §4.2, pp. 61–62 (model and fixed-state conclusion); §4.4, p. 66 (scope); §4.6, pp. 73–75 (PHYLOGENY, Theorem 7 and running time); §4.7, p. 75 (bottom-up dynamic programming).
