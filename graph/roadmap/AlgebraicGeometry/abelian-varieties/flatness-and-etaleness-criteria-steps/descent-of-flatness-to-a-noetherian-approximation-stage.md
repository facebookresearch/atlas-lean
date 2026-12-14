# Descent of flatness to a Noetherian approximation stage

Let $R \to S$ be a [local homomorphism](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md) of [local rings](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md) and let $M$ be an $S$-module. Let
$(\Lambda, \leq)$, the local ring homomorphisms $R_\lambda \to S_\lambda$, and the
$S_\lambda$-modules $M_\lambda$ be the data of a system as in
[Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md). Assume that $M$ is flat over $R$.
Then there exists $\lambda \in \Lambda$ such that $M_\lambda$ is flat over $R_\lambda$.

## Depends on

- [Local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Local maps between monoids](../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring-homomorphism.md), for local homomorphisms
- [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md)

## Proof depends on

- [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md)
- The description of $\operatorname{Tor}_1$ in The Stacks project, Algebra, Remark, Tag 00M6
- The finite generation and colimit steps in the proof of The Stacks project, Algebra,
  Lemma 10.128.3, Tag 00R6
- The flatness criterion of The Stacks project, Algebra, Tag 00MO

## Expansion

Expand the steps of the proof of The Stacks project, Algebra, Lemma 10.128.3, Tag 00R6:

- State the complete module approximation hypotheses of [Noetherian approximation of finitely presented modules](noetherian-approximation-of-finitely-presented-modules.md).
- State the $\operatorname{Tor}_1$-kernel description cited as Tag 00M6, with
  $\mathfrak m_\lambda$ the maximal ideal of $R_\lambda$.
- State the finite generation of that kernel over the Noetherian ring $S_\lambda$.
- Record the compatibility of tensor products with colimits and the vanishing, at a later stage,
  of the finitely many kernel generators, using the flatness of $M$ over $R$.
- Record the induced zero map between the $\operatorname{Tor}_1$ modules in the source proof.
- State the flatness over the residue field used in that proof and the criterion cited as
  Tag 00MO.

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.3 (Tag 00R6).
