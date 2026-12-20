# Étaleness at a point through flatness and the fibre

This node is still to be broken down: the statement is precise, but its proof is not.

Let $f \colon X \to Y$ be a morphism of schemes locally of finite presentation, $x \in X$ and
$y = f(x)$. Then $f$ is étale at $x$ if and only if the local ring map
$\mathcal{O}_{Y,y} \to \mathcal{O}_{X,x}$ is flat and the fibre $X_y \to \operatorname{Spec}
\kappa(y)$ is étale at $x$.

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md), for
  étaleness
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md), for flatness

## Proof depends on

- [Openness of the flat locus](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/is-open-set-of-flat-localization-at-prim.md),
  the Noetherian case of the openness of the flat locus
- [Étaleness of a flat algebra at a prime](../../../RingTheory/algebras-and-differentials/the-tale-locus/is-etale-at-iff-map-eq-of-flat.md), on a flat
  neighbourhood of $x$

Its other inputs are listed under Expansion.

## Expansion

A good expansion has pages for: the openness of the flat locus of a ring map of finite presentation
(the Stacks project, Algebra, Theorem 10.129.4, Tag 00RC; the Noetherian case is
[openness of the flat locus](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/is-open-set-of-flat-localization-at-prim.md)),
which makes $f$ flat on a neighbourhood of $x$, where
[étaleness of a flat algebra at a prime](../../../RingTheory/algebras-and-differentials/the-tale-locus/is-etale-at-iff-map-eq-of-flat.md) applies.

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Morphisms of Schemes, Lemma 29.37.15 (Tag 02GU), the equivalence of its conditions (1) and (2).
