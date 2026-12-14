# Fibrewise criterion of flatness for local rings, finite presentation case

This node is still to be broken down: the statement is precise, but its proof is not.

Let $R \to S \to S'$ be local homomorphisms of local rings, $\mathfrak m$ the maximal ideal of $R$
and $M$ an $S'$-module. Assume that $R \to S'$ is essentially of finite presentation, that
$R \to S$ is essentially of finite type, that $M$ is a nonzero $S'$-module of finite presentation,
that $M / \mathfrak m M$ is flat over $S / \mathfrak m S$ and that $M$ is flat over $R$. Then $S$
is essentially of finite presentation and flat over $R$, and $M$ is flat over $S$.

## Depends on

- [Fibrewise criterion with both ring maps essentially of finite presentation](fibrewise-criterion-with-both-ring-maps-of-finite-presentation.md)

## Proof depends on

- [Fibrewise criterion with both ring maps essentially of finite presentation](fibrewise-criterion-with-both-ring-maps-of-finite-presentation.md),
  The Stacks project, Algebra, Lemma 10.128.8, Tag 00R7
- [Injectivity and a flat cokernel from the closed fibre](injectivity-and-flat-cokernel-from-the-closed-fibre.md),
  The Stacks project, Algebra, Lemma 10.128.4, Tag 046Y
- [Fibrewise criterion of flatness, Noetherian case](../../../RingTheory/modules/flat-modules-and-exact-tensor-products/flat-and-flat-of-flat-of-flat-quotient-m.md),
  for the case reached by Noetherian approximation
- The polynomial-localization presentation, finite generation on the closed fibre, and
  comparison of finitely generated subideals in the proof of The Stacks project, Algebra,
  Lemma 10.128.9, Tag 05UV

## Expansion

Expand the steps of the proof of The Stacks project, Algebra, Lemma 10.128.9, Tag 05UV:

- Record the presentation $S = C_{\overline{\mathfrak q}}$, with $C$ a finite type $R$-algebra,
  followed by $S = B/J$, where $B$ is a localization at a prime ideal of a polynomial
  $R$-algebra.
- Record the finite generation of the image of $J$ in the Noetherian ring $B/\mathfrak mB$ and
  the finitely generated subideals $J' \subset J$ giving the same closed fibre as $S$.
- Apply the [criterion with both ring maps essentially of finite presentation](fibrewise-criterion-with-both-ring-maps-of-finite-presentation.md)
  to $R \to B/J' \to S'$ and $M$.
- Record the application of [injectivity from the closed fibre](injectivity-and-flat-cokernel-from-the-closed-fibre.md)
  to compare the quotients attached to nested finitely generated subideals giving that fibre.
- Record the finite-generation conclusion for $J$, and hence the essential finite presentation
  of $S$ over $R$.
- Apply the [criterion with both ring maps essentially of finite presentation](fibrewise-criterion-with-both-ring-maps-of-finite-presentation.md)
  to $R \to S \to S'$ and $M$.

The approximation inputs are [absolute Noetherian approximation of local ring maps](absolute-noetherian-approximation-of-local-ring-maps.md)
and [descent of flatness to a Noetherian approximation stage](descent-of-flatness-to-a-noetherian-approximation-stage.md).
The module approximation Tag 00QX and the injectivity criterion Tag 00ME remain steps named in
the expansions of those inputs.

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.9 (Tag 05UV), critère de platitude par fibres.
