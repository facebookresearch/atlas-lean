# Membership in a recursively enumerable category of partitions can be undecidable

There is a recursively enumerable category of partitions in which no algorithm decides whether a given partition belongs to it, and no algorithm computes the number of its partitions with k upper and ℓ lower points.

**Theorem (Faroß and Volz).** There exists a recursively enumerable [category of partitions](categories-of-partitions.md) $\mathcal C$ such that:

1. the problem of deciding, for a partition $p$, whether $p\in\mathcal C$ is undecidable;
2. no Turing machine computes $|\mathcal C(k,\ell)|$ for all $k,\ell\in\mathbb N$.

(Theorem 1 of the introduction, combining Theorem 4.9 and Corollary 4.10 of the source.)

Without the requirement of recursive enumerability, undecidable membership is immediate, since there are uncountably many categories of partitions (Raum and Weber, Theorem 5.6) but only countably many Turing machines. For the familiar categories, such as all partitions, pair partitions or non-crossing partitions, both problems are easy.

## Depends on

- [Categories of partitions](categories-of-partitions.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Laws of a group](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/law-subgroup.md)
- [Varieties of groups](../../../GroupTheory/varieties-and-equations/axiomatizable-classes-of-groups/is-variety.md)
- [Consequences of finitely many group laws](../../../GroupTheory/varieties-and-equations/varieties-of-groups/decidability-of-consequences-of-laws/is-law-consequence.md)
- [A finitely based variety with undecidable laws](../../../GroupTheory/varieties-and-equations/varieties-of-groups/decidability-of-consequences-of-laws/law-consequence-decidable-refuted.md)
- [One-row partition encoded by a label sequence](partition-from-label-sequence.md)
- [A category of partitions from a letter-invariant normal subgroup](partition-category-from-invariant-subgroup.md)
- [Fully invariant subgroups of the even-word subgroup are normal and letter-invariant](even-word-subgroup-invariance.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Enumerable languages are recognizable](../../../TheoryOfComputation/computability/enumerators/tm2-recognizable-of-enumerates.md)
- [Computable counts decide membership in an enumerable category of partitions](partition-counts-decide-membership.md)

## Expansion

The construction uses the [one-row label encoding](partition-from-label-sequence.md), the [construction of a category from a normal subgroup stable under letter identifications](partition-category-from-invariant-subgroup.md), and the [invariance assertion of Proposition 4.6](even-word-subgroup-invariance.md), including the case $H=E$. The [counting reduction](partition-counts-decide-membership.md) in Corollary 4.10 computes the count for the input partition's row sizes, then enumerates until exactly that many distinct partitions of those sizes have appeared. A zero count requires no enumeration.

The remaining steps are:

- Kleiman's theorem that a finitely based variety of groups can have an undecidable identity problem (Proposition 4.2); the bijection sending a variety to its fully invariant subgroup of identities in the countably generated free group $F_\infty$ (Proposition 4.3); and the substitution-closure description and recursive enumeration of its identities when the basis is finite (Remark 4.4).
- The isomorphism from $F_\infty$ onto the even-word subgroup $E$ of the countable free product of cyclic groups of order two, given by $x_n\mapsto a_1a_{n+1}$ for every positive integer $n$.
- The full Raum–Weber bijection, beyond the construction direction, between letter-invariant normal subgroups and group-theoretical categories of partitions (Faroß–Volz Proposition 4.5; Raum–Weber Theorems 4.4 and 4.6). The distinguished partition has blocks $\{1,2,2',3'\}$ and $\{3,1'\}$, with unprimed points in the upper row and primed points in the lower row. Faroß and Volz call categories containing it hyperoctahedral; Raum and Weber instead use that term for categories containing the four-point block and excluding the partition of two points into singleton blocks.
- The effective reduction of Lemma 4.8 and Theorem 4.9, for a fixed finite basis of a variety with undecidable laws:
    - A computable map $w\mapsto p(w)$ from group words to one-row partitions such that $p(w)\in\mathcal C$ if and only if $w=1$ is a consequence of the basis.
    - A computable enumeration of the same category $\mathcal C$, not just its one-row partitions.

## Sources

- N. Faroß and S. Volz, "Algorithmic problems in categories of partitions", in *Proceedings of the 2025 International Symposium on Symbolic and Algebraic Computation (ISSAC 2025)*, pp. 25–33, ACM, 2025, doi:[10.1145/3747199.3747543](https://doi.org/10.1145/3747199.3747543); read in arXiv:2502.05373v1 ([arXiv](https://arxiv.org/abs/2502.05373v1)): the main theorem in the introduction, and Proposition 4.2 (Kleiman), Proposition 4.3, Remark 4.4, Propositions 4.5 and 4.6, Lemma 4.8, Theorem 4.9 and Corollary 4.10 in Section 4 of arXiv:2502.05373v1.
- S. Raum and M. Weber, "Easy quantum groups and quantum subgroups of a semi-direct product quantum group", *Journal of Noncommutative Geometry* 9(4), 2016, pp. 1261–1293, doi:[10.4171/JNCG/223](https://doi.org/10.4171/JNCG/223); read as arXiv:1311.7630v2, <https://arxiv.org/abs/1311.7630v2>: Section 2.4.2 (hyperoctahedral categories), Theorems 4.4 and 4.6 (the correspondence with group-theoretical categories), Theorem 5.6 (uncountably many easy quantum groups) and Proposition 5.3, which states that $E$ is fully characteristic in $\mathbb Z_2^{*\infty}$; this fails, since the endomorphism with $a_1 \mapsto 1$ and $a_i \mapsto a_i$ for $i \ge 2$ sends $a_1 a_2 \in E$ to $a_2 \notin E$.
