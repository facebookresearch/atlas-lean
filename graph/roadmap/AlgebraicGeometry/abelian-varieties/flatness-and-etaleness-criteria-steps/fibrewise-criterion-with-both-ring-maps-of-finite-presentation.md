# Fibrewise criterion with both ring maps essentially of finite presentation

Let $R \to S \to S'$ be [local homomorphisms](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md), let $\mathfrak m$ be the maximal ideal
of $R$, and let $M$ be an $S'$-module. Assume that both $R \to S$ and $R \to S'$ are essentially
of finite presentation, that $M$ is a nonzero $S'$-module of [finite presentation](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md), that
$M/\mathfrak mM$ is flat over $S/\mathfrak mS$, and that $M$ is flat over $R$. Then $S$ is flat
over $R$ and $M$ is flat over $S$.

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md), for local homomorphisms
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)

## Proof depends on

- [Absolute Noetherian approximation of local ring maps](absolute-noetherian-approximation-of-local-ring-maps.md)
- [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md)
- [Descent of flatness to a Noetherian approximation stage](descent-of-flatness-to-a-noetherian-approximation-stage.md)
- [Fibrewise criterion of flatness, Noetherian case](../../../RingTheory/modules/flat-modules-and-exact-tensor-products/flat-and-flat-of-flat-of-flat-quotient-m.md),
  The Stacks project, Algebra, Tag 00MP
- The descent of finite presentations, localization properties, and final base-change step in
  the proof of The Stacks project, Algebra, Lemma 10.128.8, Tag 00R7

## Expansion

Expand the steps of the proof of The Stacks project, Algebra, Lemma 10.128.8, Tag 00R7:

- Use [absolute Noetherian approximation of local ring maps](absolute-noetherian-approximation-of-local-ring-maps.md)
  for the local approximation of $R$ and the descent of a presentation of $S$.
- Descend the finite presentation of $S'$ and the matrix of a finite presentation of $M$.
- Record the localization properties of the transition maps for the ring approximations and
  the module base-change isomorphisms.
- Apply [descent of flatness to a Noetherian approximation stage](descent-of-flatness-to-a-noetherian-approximation-stage.md)
  to the approximation of $M$ over $R$.
- Record the closed-fibre colimits and their transition properties; state the module
  approximation input [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md) for this system.
- Apply [descent of flatness to a Noetherian approximation stage](descent-of-flatness-to-a-noetherian-approximation-stage.md)
  to the closed-fibre modules.
- Verify the hypotheses of the [Noetherian case](../../../RingTheory/modules/flat-modules-and-exact-tensor-products/flat-and-flat-of-flat-of-flat-quotient-m.md)
  at a selected stage, including its nonzero-module hypothesis.
- Record the passage from the selected stage to the flatness of $S$ over $R$ and of $M$ over $S$,
  using the final base-change step of the source proof.

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.8 (Tag 00R7).
