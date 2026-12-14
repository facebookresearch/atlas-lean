# Injectivity and a flat cokernel from the closed fibre

Let $R \to S$ be a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md), and let $\mathfrak m$ be the maximal ideal
of $R$. Let $M$ and $N$ be $S$-modules and let $u : M \to N$ be an $S$-linear map. Assume that
$S$ is essentially of finite presentation over $R$, that $M$ and $N$ are [finitely presented](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md) over
$S$, that $N$ is flat over $R$, and that the induced map
$\overline{u} : M/\mathfrak mM \to N/\mathfrak mN$ is injective. Then $u$ is injective and
$N/u(M)$ is flat over $R$.

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md), for local homomorphisms
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)

## Proof depends on

- [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md)
- [Descent of flatness to a Noetherian approximation stage](descent-of-flatness-to-a-noetherian-approximation-stage.md)
- The residue-field comparison and localization steps in the proof of The Stacks project,
  Algebra, Lemma 10.128.4, Tag 046Y
- The injectivity criterion of The Stacks project, Algebra, Tag 00ME

## Expansion

Expand the steps of the proof of The Stacks project, Algebra, Lemma 10.128.4, Tag 046Y:

- State the approximation of $R \to S$, of both modules, and of their map using [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md).
- Apply [descent of flatness to a Noetherian approximation stage](descent-of-flatness-to-a-noetherian-approximation-stage.md)
  to the approximation of $N$.
- Introduce the stage maximal ideals $\mathfrak m_\lambda$, the residue fields
  $\kappa_\lambda = R_\lambda/\mathfrak m_\lambda$ and $\kappa = R/\mathfrak m$, and the source's
  comparison maps $\Psi_\lambda$.
- Record the Noetherian finite-generation step for the kernels of $\Psi_\lambda$, their descent
  to a later residue-field stage, and the localization step giving eventual injectivity.
- Record the descent of the closed-fibre injectivity of $\overline{u}$ to
  $\overline{u_\lambda}$.
- State the injectivity and flat-cokernel criterion cited as Tag 00ME and the passage to the
  colimit.

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.4 (Tag 046Y).
