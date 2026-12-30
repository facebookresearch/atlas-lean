# Pair-edge incidence matrix of a phylogenetic tree

Let $T$ be a finite unrooted tree with leaves labelled bijectively by a finite set $X$ with $|X|\ge 2$ and all other vertices of degree at least three. Write $E$ for its edges. The **pair-edge incidence matrix** $S_T$ has real entries, one row for each unordered pair of distinct labels and one column for each edge. Its entry at $\{x,y\},e$ is $1$ if the path between the leaves labelled $x$ and $y$ uses $e$, and $0$ otherwise.

In split notation, choose one component of $T$ after deleting $e$ and let $A_e$ be its set of labels. The column for $e$ is the split metric $\delta_{A_e}$ on these pairs: the entry is $1$ when exactly one of $x,y$ belongs to $A_e$ and $0$ when both or neither do.

## Depends on

- [Phylo Tree](../../../splits-and-quartets/rf-optimal-gene-tree-refinement-and-completion/phylo-tree.md)
- [Edge Sides](../../../splits-and-quartets/rf-optimal-gene-tree-refinement-and-completion/edge-sides.md)
- [Taxa on one side of a tree edge](../side.md)
- [Split Metric](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/split-decomposition/split-metric.md)

## Proof depends on

None.

## Sources

- R. Mihaescu and L. Pachter, [*Combinatorics of least-squares trees*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2533170/), PNAS 105 (2008), Definition 1 (row and column indices and path entries).
- C. Semple and M. Steel, [*Cyclic permutations and evolutionary trees*](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/cyclic.pdf), Advances in Applied Mathematics 32 (2004), §§1–2, pp. 669–671 (tree convention and edge splits).
- A. W. M. Dress, K. T. Huber and M. Steel, [*‘Lassoing’ a phylogenetic tree I: basic properties, shellings, and covers*](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/lasso.pdf), Journal of Mathematical Biology 65 (2012), §2.1, p. 79, equation (1) and the following paragraph (path edges as separating edges).
