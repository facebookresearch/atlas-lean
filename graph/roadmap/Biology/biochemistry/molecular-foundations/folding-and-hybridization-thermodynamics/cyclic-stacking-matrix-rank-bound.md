# Rank bound and kernel of a cyclic stacking matrix

SantaLucia reports that end-free polymer data determine at most eight
independent parameter combinations (not read; unverified).
Let $M\ge0$ be the number of cyclic words in a design, each of length at
least two on $\{A,T,C,G\}$. Let $S\in\mathbb R^{M\times10}$ be the stacking matrix,
with the [doublet-count vector](nearest-neighbor-doublet-counts.md) of word $i$
in row $i$. There are no initiation columns. Let $K\subseteq\mathbb R^{10}$ be
the span of the coefficient vectors of the two
[composition closure relations](cyclic-doublet-composition-constraints.md)
in the same column order. Then

$$K\subseteq\ker S,\qquad \operatorname{rank} S\le\min(M,8).$$

The rank is eight exactly when $\ker S=K$, or equivalently when the row
space is the common zero set of the two closure relations in $\mathbb R^{10}$.

## Context

This is the rank bound for the idealisation without ends. SantaLucia reports
nine determinable combinations for dumbbells with fixed termini and that
full rank can occur with stacking and initiation columns for oligonucleotides
(not read; unverified). These are separate settings, not consequences of the
cyclic rank bound.

## Depends on

- [Nearest-neighbor doublet counts](nearest-neighbor-doublet-counts.md)

## Proof depends on

- [Two composition constraints on cyclic doublet counts](cyclic-doublet-composition-constraints.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- [J. SantaLucia Jr., *A unified view of polymer, dumbbell, and oligonucleotide DNA nearest-neighbor thermodynamics* (Methods, The Rank of the Stacking Matrix; ref. 10 as cited there)][santalucia1998unified], *Proceedings of the National Academy of Sciences USA* 95(4) (1998), 1460–1465, [DOI](https://doi.org/10.1073/pnas.95.4.1460). The [open-access copy](https://pmc.ncbi.nlm.nih.gov/articles/PMC19045/) is recorded as read at that subsection: column rank and invariants, eight for polymers due to the composition constraints, nine for dumbbells, full parameter sets for oligonucleotides, nonunique least-squares parameters and the SVD solution, and uniqueness of $AA/TT$ and $GG/CC$. The eight independent sequences credited to Vologodskii and coauthors are displayed as an image.
