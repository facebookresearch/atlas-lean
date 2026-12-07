# A fixed rational subset of the two-dimensional lamplighter group with undecidable membership

For every $n \ge 2$, the wreath product $\mathbb{Z}/n\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$ contains a fixed rational subset whose membership problem is undecidable; hence $G \wr (\mathbb{Z} \times \mathbb{Z})$ has undecidable rational subset membership problem for every non-trivial finitely generated group $G$.

For $n \ge 2$ let $\mathbb{Z}/n\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$ be the restricted wreath product. Then (source):

1. there is a fixed rational subset of $\mathbb{Z}/n\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$ whose membership problem is undecidable (Theorem 10);
2. for every non-trivial finitely generated group $G$, the wreath product $G \wr (\mathbb{Z} \times \mathbb{Z})$ has a fixed rational subset with undecidable membership problem, so its rational subset membership problem is undecidable (Corollary 11). The source states clause 2 for every non-trivial group; it is restricted here to finitely generated $G$, for which $G \wr (\mathbb{Z} \times \mathbb{Z})$ is finitely generated and its elements are words over a finite alphabet.

## Depends on

- [Rational subset membership problem](rational-subset-membership-problem.md)
- [Membership problem for a subset of a finitely generated group](membership-problem-for-a-subset.md)
- [Group](../../../group-basics/group.md)
- [Restricted wreath product](../../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A fixed submonoid of Z wr (Z x Z) with undecidable membership](submonoid-membership-wreath-z-by-z-squared.md)

## Expansion

For a ring $R = \mathbb{Z}/n\mathbb{Z}$ the source constructs a free $R[\mathbb{Z} \times \mathbb{Z}]$-module $M$ of finite rank and a fixed finite subset $F$ of non-zero elements whose subset sum problem is undecidable (Theorem 8): whether a given $m \in M$ equals $\sum_{i=1}^{k} g_i f_i$ for pairwise distinct $g_1, \dots, g_k \in \mathbb{Z} \times \mathbb{Z}$ and $f_1, \dots, f_k \in F$, not necessarily distinct, again from a tiling problem. A fixed rational subset of $M \rtimes (\mathbb{Z} \times \mathbb{Z})$ then encodes the subset sum problem (Proposition 9), and $M \rtimes (\mathbb{Z} \times \mathbb{Z})$ embeds in $\mathbb{Z}/n\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$. For the corollary, a non-trivial group $G$ contains an infinite cyclic or a non-trivial finite cyclic subgroup, so $G \wr (\mathbb{Z} \times \mathbb{Z})$ contains a copy of $\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$, which has a fixed finitely generated submonoid (a rational subset) with undecidable membership, or of some $\mathbb{Z}/n\mathbb{Z} \wr (\mathbb{Z} \times \mathbb{Z})$.

## Sources

- M. Lohrey and B. Steinberg, "Tilings and submonoids of metabelian groups", Theory of Computing Systems 48 (2011), no. 2, 411–427, https://doi.org/10.1007/s00224-010-9264-9; read in arXiv:0903.0648v1 (Theorem 8, Proposition 9, Theorem 10 and Corollary 11 in the section on rational subsets of two-dimensional lamplighter groups of arXiv:0903.0648v1).
