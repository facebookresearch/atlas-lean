# Injectivity and a flat cokernel from the closed fibre

Fix a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) $R\to S$ of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md) with $S$ essentially of finite presentation over $R$, write $\mathfrak m$ for the [maximal ideal](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md) of $R$, and let $u\colon M\to N$ be an $S$-[linear map](../../../Algebra/modules/linear-map.md) between $S$-[modules](../../../Algebra/modules/module.md) of [finite presentation](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md). Suppose $N$ is flat over $R$ and the reduction $\overline u\colon M/\mathfrak mM\to N/\mathfrak mN$ is injective. Then $u$ itself is injective, and its cokernel $N/u(M)$ is again flat over $R$.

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

- Prove that for a local homomorphism $R\to S$ of local rings with $S$ Noetherian, a flat $R$-module $M$, a finite $S$-module $N$ and an $R$-linear map $u:N\to M$ such that $N/\mathfrak mN\to M/\mathfrak mM$ is injective, $u$ is injective and $M/u(N)$ is flat over $R$ (The Stacks project authors, 2026, Tag 00ME).

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.4 (Tag 046Y).
