# Injectivity and a flat cokernel from the closed fibre

Let $R \to S$ be a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md), and let $\mathfrak m$ be the [maximal ideal](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)
of $R$. Let $M$ and $N$ be $S$-[modules](../../../Algebra/modules/module.md) and let $u : M \to N$ be an $S$-linear map. Assume that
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

## Proof depends on

- [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md)
- [Descent of flatness to a Noetherian approximation stage](descent-of-flatness-to-a-noetherian-approximation-stage.md)
- The residue-field comparison and localization steps in the proof of The Stacks project,
  Algebra, Lemma 10.128.4, Tag 046Y
- The injectivity criterion of The Stacks project, Algebra, Tag 00ME

## Expansion

- Prove the injectivity and flat-cokernel criterion cited as Tag 00ME.

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.4 (Tag 046Y).
