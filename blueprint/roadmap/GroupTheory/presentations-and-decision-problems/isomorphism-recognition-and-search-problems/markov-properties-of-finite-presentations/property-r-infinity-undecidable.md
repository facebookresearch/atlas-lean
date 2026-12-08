# Property R∞ is undecidable for finitely presented groups

No algorithm decides, given a finite presentation, whether the group it presents has property $R_\infty$, infinitely many twisted conjugacy classes for every automorphism.

**Theorem (Fournier-Facio, Iveson, Martino, Sgobbi and Wong).** The [property $R_\infty$](../../../automorphisms/fixed-points-of-automorphisms/twisted-conjugacy-classes/property-r-infinity.md) is undecidable among finitely presented groups: there is no algorithm that takes as input a finite presentation $\langle X \mid R\rangle$ and decides whether the group it presents has property $R_\infty$ (Corollary 4.1.11 of the source, stated in Section 1 and proved in Section 4).

## Depends on

- [Property R∞](../../../automorphisms/fixed-points-of-automorphisms/twisted-conjugacy-classes/property-r-infinity.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Triviality of finitely presented groups is undecidable](triviality-of-finite-presentations-undecidable.md)

## Expansion

Given a finite presentation of $G$, form $\Gamma = \mathbb{Z} * G = \langle X, t \mid R\rangle$. If $G$ is trivial then $\Gamma \cong \mathbb{Z}$, which does not have $R_\infty$. If $G$ is non-trivial, $\Gamma$ is a finitely generated group that splits as a non-trivial free product of finitely many freely indecomposable groups, so it has $R_\infty$ by Theorem 4.1.10 of the source (proved with train track maps for free products and limit trees, using criteria of Levitt and Lustig; the infinite dihedral group is treated separately, in Appendix A). An algorithm for $R_\infty$ would therefore decide triviality of finitely presented groups. A good expansion also links Theorem 4.1.10: a finitely generated group that splits as a non-trivial free product of finitely many freely indecomposable groups has property $R_\infty$.

## Sources

- Francesco Fournier-Facio, Harry Iveson, Armando Martino, Wagner Sgobbi and Peter Wong, "Property $R_\infty$ for groups with infinitely many ends", *Geometriae Dedicata* 220(3):25, 2026, doi:[10.1007/s10711-026-01078-x](https://doi.org/10.1007/s10711-026-01078-x). Numbering of the version read, arXiv:2504.12002v3: Corollary 4.1.11 (stated in Section 1, proved in Section 4), Theorem 4.1.10 on free products in Section 4, and Appendix A on the infinite dihedral group.
