# Surjective homomorphisms onto reduced group schemes are flat

This node is still to be broken down: the statement is precise, but its proof is not (see
Expansion).

Let $k$ be a field and $f \colon G \to H$ a homomorphism of group schemes of finite type over $k$
with $H$ reduced. If $f$ is surjective, then $f$ is faithfully flat. In particular a surjective
homomorphism onto a smooth group scheme over $k$ is flat.

**Proof sketch.** An open subset of $H$ meeting only one irreducible component of $H$ is integral, as $H$ is
reduced, and by
[generic flatness](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/exists-ne-zero-flat-localization-tensor.md)
$f$ is flat over a nonempty open subset of it; as $f$ is surjective this gives a point of $G$ at
which $f$ is flat, and translations make $f$ flat everywhere.

## Depends on

- [Group schemes over a base](group-schemes-over-a-base.md), for homomorphisms of group schemes
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md), for flatness
- [Smooth morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md),
  for smooth targets

## Proof depends on

- [Generic flatness](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/exists-ne-zero-flat-localization-tensor.md),
  for a point of flatness
- [Openness of the flat locus](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/is-open-set-of-flat-localization-at-prim.md),
  the affine Noetherian case of the openness of the flat locus, for the translation step
- [Density of rational points over an algebraically closed field](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/points-and-sections-of-schemes/dense-set-of-exists-section-of-is-alg-cl.md),
  for the translation step
- [Smooth schemes over a field are reduced](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-reduced-of-smooth-over-field.md),
  for smooth targets

Its other inputs are listed under Expansion.

## Expansion

A good expansion has a page for the translation step of the proof sketch: a homomorphism of group
schemes of finite type over a field that is flat at one point is flat, cited to a source that states
this form. Its proof uses the openness of the flat locus of a morphism of schemes locally of finite
type over a field, from the affine Noetherian case,
[openness of the flat locus](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/is-open-set-of-flat-localization-at-prim.md);
the translations of a group scheme over a field by its points, and their compatibility with a
homomorphism; and the
[density of rational points over an algebraically closed field](../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/points-and-sections-of-schemes/dense-set-of-exists-section-of-is-alg-cl.md)
in the closed subsets of a scheme locally of finite type.

## Sources

- D. Robert, *Theory of abelian varieties and their moduli spaces*, draft book (version of 7 March
  2023), <https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/books/avtheory.pdf>:
  Proposition B.1.4, third item, p. 86 ("If $G'$ is reduced, then $f$ is faithfully flat
  $\Leftrightarrow$ $f$ is surjective"), and its proof, p. 87 ("by generic flatness and
  transitivity $f$ is fppf if it is surjective"); Proposition 2.3.15 and its proof, p. 16, which
  uses it on the fibres.
- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Morphisms of Schemes, Proposition 29.28.1 (Tag 052A), generic flatness.
