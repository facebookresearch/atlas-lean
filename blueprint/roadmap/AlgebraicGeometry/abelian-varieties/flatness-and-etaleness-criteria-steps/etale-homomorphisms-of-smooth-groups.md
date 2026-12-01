# Étale homomorphisms of smooth group schemes

This node is still to be broken down: the statement is precise, but its proof is not.

Let $k$ be a field and $f \colon G \to H$ a homomorphism of smooth group schemes of finite type
over $k$. Then $f$ is étale if and only if its differential
$df_e \colon \operatorname{Lie}(G) \to \operatorname{Lie}(H)$ at the identity is an isomorphism.

## Depends on

- [Group schemes over a base](group-schemes-over-a-base.md), for homomorphisms of group schemes
- [Tangent space at the identity of a group scheme](tangent-space-at-the-identity.md), for the
  differential
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  étaleness
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md),
  for smooth group schemes

## Proof depends on

- [Étaleness at a point through flatness and the fibre](etaleness-at-a-point-through-flatness-and-the-fibre.md),
  for étaleness at the identity

Its other inputs are listed under Expansion.

## Expansion

A good expansion has pages for: the criterion that a morphism of smooth $k$-schemes is étale at a
$k$-rational point exactly when its map on tangent spaces there is an isomorphism, through the
cotangent spaces of the local rings (the Stacks project, Varieties, Section 33.16, Tag 0B28) and
[étaleness at a point through flatness and the fibre](etaleness-at-a-point-through-flatness-and-the-fibre.md);
and the passage from the identity to every point by translations, after base change to an algebraic
closure, as for [flatness](flatness-of-homomorphisms-spreads-by-translations.md) ("by homogeneity"
in Milne's proof).

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: the proof of Theorem I.7.2, p. 33 ("$n_A$ is
  etale at $0$, and hence (by homogeneity) at every point").
