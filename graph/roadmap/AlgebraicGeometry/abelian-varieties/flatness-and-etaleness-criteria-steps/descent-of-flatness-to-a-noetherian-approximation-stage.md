# Descent of flatness to a Noetherian approximation stage

Let $R \to S$ be a local homomorphism of local rings and let $M$ be an $S$-module. Let
$(\Lambda, \leq)$, the local ring homomorphisms $R_\lambda \to S_\lambda$, and the
$S_\lambda$-modules $M_\lambda$ be the approximation data of The Stacks project, Algebra,
Section 10.127, Tag 00QX, with all the hypotheses of that lemma. Assume that $M$ is flat over $R$.
Then there exists $\lambda \in \Lambda$ such that $M_\lambda$ is flat over $R_\lambda$.

## Depends on

- The Stacks project, Algebra, Section 10.127, Tag 00QX: the module approximation data and their
  hypotheses

## Proof depends on

- The module approximation of The Stacks project, Algebra, Section 10.127, Tag 00QX
- The description of $\operatorname{Tor}_1$ in The Stacks project, Algebra, Remark, Tag 00M6
- The finite generation and colimit steps in the proof of The Stacks project, Algebra,
  Lemma 10.128.3, Tag 00R6
- The flatness criterion of The Stacks project, Algebra, Tag 00MO

## Expansion

Expand the steps of the proof of The Stacks project, Algebra, Lemma 10.128.3, Tag 00R6:

- State the complete module approximation hypotheses of Tag 00QX.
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
