# Almost multilinear Dowling geometries detect a nontrivial generator

Let $G=\langle S\mid R\rangle$ have a symmetric triangular presentation $P$ with identity symbol $e$. Mark a generator $s\in S$, and let $\mathcal E(P,s)$ be its extended subordinate family. The two directions have different hypotheses.

- **From a matroid to the group (Theorem 9.17).** If some $M\in\mathcal E(P,s)$ is almost multilinear, then $s\ne 1$ in $G$. Here the ranks of $M$ may be approximated by scaled linear polymatroids over arbitrary fields. This implication assumes neither soficity nor torsion-freeness.
- **From the group to a matroid (Theorem 9.16).** If $G$ is torsion-free and sofic and $s\ne 1$ in $G$, then some $M\in\mathcal E(P,s)$ is almost multilinear. In fact, the proof produces a member almost multilinear over $\mathbb C$: the same matroid admits arbitrarily accurate approximations over that field.

For the first direction, the geometry arises after identifying generator symbols and adjoining triangular relators. Almost multilinearity separates the remaining generator symbols in the resulting group (Theorem 9.12). The quotient map from $G$ therefore cannot identify $s$ with the identity. For the converse, choose the equivalence relation of actual equality in $G$. Since $s\ne 1$, this is one of the allowed identifications. Approximate complex matrix representations separate the distinct elements in normalized rank distance, and Theorem 9.11 converts these approximations into representations of a subordinate geometry.

## Depends on

- [Extended subordinate families of partial Dowling geometries](extended-subordinate-dowling-geometries.md)
- [Almost multilinear matroids over a field](almost-multilinear-matroids.md)
- [Sofic groups](../../../Geometry/geometric-group-theory/sofic-groups/is-sofic.md)

## Proof depends on

- [Subordinate families of partial Dowling geometries](subordinate-dowling-geometries.md)
- [Normalized rank of a complex matrix](../../../LinearAlgebra/not-yet-classified/rank-metric-stability/normalized-rank.md)

## Sources

- Lukas Kühne and Geva Yashfe, “On entropic and almost multilinear representability of matroids,” *Duke Mathematical Journal* 175 (2026), no. 8, 1363–1451, [doi:10.1215/00127094-2025-0047](https://doi.org/10.1215/00127094-2025-0047). [Theorems 9.16 and 9.17 of arXiv:2206.03465v3](https://arxiv.org/html/2206.03465v3#S9.Thmtheorem16) and their proofs; Lemma 2.13 (characteristic zero), Theorems 9.11 and 9.12, and Definition 9.15.
