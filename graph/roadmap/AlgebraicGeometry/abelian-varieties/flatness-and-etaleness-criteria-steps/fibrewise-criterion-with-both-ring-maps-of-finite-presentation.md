# Fibrewise criterion with both ring maps essentially of finite presentation

Let $R \to S \to S'$ be [local homomorphisms](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md), let $\mathfrak m$ be the [maximal ideal](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
of $R$, and let $M$ be an $S'$-[module](../../../Algebra/modules/module.md). Assume that both $R \to S$ and $R \to S'$ are essentially
of finite presentation, that $M$ is a nonzero $S'$-module of [finite presentation](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md), that
$M/\mathfrak mM$ is flat over $S/\mathfrak mS$, and that $M$ is flat over $R$. Then $S$ is flat
over $R$ and $M$ is flat over $S$.

## Expansion

- Define a ring map $R\to S$ to be essentially of finite type when $S$ is a localization of a finitely generated $R$-algebra (The Stacks Project, Tag 00QM).
- Define a ring map $R\to S$ to be essentially of finite presentation when $S$ is a localization of a finitely presented $R$-algebra (The Stacks Project, Tag 00QM).
- Define an $R$-module $M$ to be flat when for every exact sequence $N_1\to N_2\to N_3$ of $R$-modules the sequence $N_1\otimes_RM\to N_2\otimes_RM\to N_3\otimes_RM$ is exact (The Stacks Project, Tag 00HB).

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md)
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)
- [Maximal ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
- [Module over a semiring](../../../Algebra/modules/module.md)

## Proof depends on

- [Absolute Noetherian approximation of local ring maps](absolute-noetherian-approximation-of-local-ring-maps.md)
- [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md)
- [Descent of flatness to a Noetherian approximation stage](descent-of-flatness-to-a-noetherian-approximation-stage.md)
- [Fibrewise criterion of flatness, Noetherian case](../../../RingTheory/modules/flat-modules-and-exact-tensor-products/flat-and-flat-of-flat-of-flat-quotient-m.md)

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.8 (Tag 00R7).
