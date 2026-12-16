# Injectivity and a flat cokernel from the closed fibre

Let $R \to S$ be a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md), and let $\mathfrak m$ be the [maximal ideal](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
of $R$. Let $M$ and $N$ be $S$-[modules](../../../Algebra/modules/module.md) and let $u : M \to N$ be an $S$-[linear map](../../../Algebra/modules/linear-map.md). Assume that
$S$ is essentially of finite presentation over $R$, that $M$ and $N$ are [finitely presented](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md) over
$S$, that $N$ is flat over $R$, and that the induced map
$\overline{u} : M/\mathfrak mM \to N/\mathfrak mN$ is injective. Then $u$ is injective and
$N/u(M)$ is flat over $R$.

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md)
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)
- [Maximal ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)

## Proof depends on

- [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md)
- [Descent of flatness to a Noetherian approximation stage](descent-of-flatness-to-a-noetherian-approximation-stage.md)

## Expansion

- Define a ring map $R\to S$ to be essentially of finite type when $S$ is a localization of a finitely generated $R$-algebra (The Stacks Project, Tag 00QM).
- Define a ring map $R\to S$ to be essentially of finite presentation when $S$ is a localization of a finitely presented $R$-algebra (The Stacks Project, Tag 00QM).
- Define an $R$-module $M$ to be flat when for every exact sequence $N_1\to N_2\to N_3$ of $R$-modules the sequence $N_1\otimes_RM\to N_2\otimes_RM\to N_3\otimes_RM$ is exact (The Stacks Project, Tag 00HB).
- Prove that for a local homomorphism $R\to S$ of local rings with $S$ Noetherian, a flat $R$-module $M$, a finite $S$-module $N$ and an $R$-linear map $u:N\to M$ such that $N/\mathfrak mN\to M/\mathfrak mM$ is injective, $u$ is injective and $M/u(N)$ is flat over $R$ (The Stacks Project, Tag 00ME).

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.4 (Tag 046Y).
