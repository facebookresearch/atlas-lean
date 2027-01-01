# Level-1 explainable graphs are closed under substitution, disjoint union and join

Use the class Lev-1-Ex from [the near-cograph characterization](near-cograph-characterization-of-level-1-explainable-graphs.md). For vertex-disjoint graphs $H, H'$ and $v \in V(H)$, let $H \odot_v H'$ replace $v$ by $H'$, joining every former neighbor of $v$ to all of $V(H')$.

**Theorem 4.24.** The class Lev-1-Ex is closed under this operation and under disjoint union and join.

## Depends on

- [Near-cograph characterization of level-1 explainable graphs](near-cograph-characterization-of-level-1-explainable-graphs.md)

## Proof sketch

Substitution closure mirrors modular decomposition: a module of $G$ can be explained by an independent subnetwork hung below the vertex that explains it in the quotient.

## Sources

- A. Lindeberg, G. E. Scholz, N. Wieseke, M. Hellmuth, "Orthology and Near-Cographs in the Context of Phylogenetic Networks", *Algorithms for Molecular Biology* 20(1) (2025), 19, Definition 4.23 and Theorem 4.24, <https://doi.org/10.1186/s13015-025-00285-7> (preprint arXiv:2502.08746).
