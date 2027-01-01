# Linear independence of the edge split metrics

Let $T$ be a finite unrooted tree whose leaves are labelled bijectively by a finite set $X$ with $|X|\ge 2$ and whose other vertices have degree at least three. Let $E$ be its edge set and $S_T$ its pair-edge incidence matrix.

The columns of $S_T$, the split metrics of the edges restricted to unordered pairs of distinct labels, are linearly independent over $\mathbb R$. In other words, for any two real edge weightings $w,w' : E \to \mathbb R$,

$$S_T w = S_T w' \quad\Longrightarrow\quad w=w'.$$

## Depends on

- [Phylo Tree](../../../splits-and-quartets/rf-optimal-gene-tree-refinement-and-completion/phylo-tree.md)
- [Pair-edge incidence matrix of a phylogenetic tree](pair-edge-incidence.md)
- [Split Metric](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/split-decomposition/split-metric.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

None.

## Sources

- R. Mihaescu and L. Pachter, [*Combinatorics of least-squares trees*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2533170/), PNAS 105 (2008), Definitions 1–2 and Lemma 1, equation (5) (real edge weights and full rank).
- C. Semple and M. Steel, [*Cyclic permutations and evolutionary trees*](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/cyclic.pdf), Advances in Applied Mathematics 32 (2004), §§1–2, pp. 669–671 (phylogenetic trees and their edge splits).
- C. Semple and M. Steel, *Phylogenetics*, Oxford University Press (2003), split decomposition of tree metrics (not read; unverified).
