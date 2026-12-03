# Flatness of homomorphisms of group schemes spreads by translations

This node is still to be broken down: the statement is precise, but its proof is not.

Let $k$ be a field and $f \colon G \to H$ a homomorphism of group schemes of finite type over $k$.
If $f$ is flat at one point of $G$, then $f$ is flat.

**Proof sketch.** After base change to an algebraic closure $\bar k$, which is faithfully flat and so neither creates
nor destroys flatness, the flat locus of $f_{\bar k}$ is open and nonempty, so it contains a
$\bar k$-point $h$. Since $f(g g') = f(g) f(g')$, left translation by a $\bar k$-point $g$ of
$G_{\bar k}$ is compatible with left translation by $f(g)$ on $H_{\bar k}$, and both are
isomorphisms, so the flat locus is stable under these translations; translating $h$ by $g h^{-1}$
puts every $\bar k$-point in it. Its complement is closed with no $\bar k$-point, hence empty.

## Depends on

- [Group schemes over a base](group-schemes-over-a-base.md), for homomorphisms of group schemes
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md), for flatness

## Proof depends on

- [Openness of the flat locus](../../../RingTheory/not-yet-classified/is-open-set-of-flat-localization-at-prim.md),
  the affine Noetherian case of the openness of the flat locus
- [Density of rational points over an algebraically closed field](../../schemes-and-morphisms/points-and-sections-of-schemes/dense-set-of-exists-section-of-is-alg-cl.md),
  for the closed complement with no $\bar k$-point

Its other inputs are listed under Expansion.

## Expansion

A good expansion has pages for: the openness of the flat locus of a morphism of schemes locally of
finite type over a field, from the affine Noetherian case,
[openness of the flat locus](../../../RingTheory/not-yet-classified/is-open-set-of-flat-localization-at-prim.md);
the translations of a group scheme over a field by its points, and their compatibility with a
homomorphism; and the
[density of rational points over an algebraically closed field](../../schemes-and-morphisms/points-and-sections-of-schemes/dense-set-of-exists-section-of-is-alg-cl.md)
in the closed subsets of a scheme locally of finite type. It also cites a source that states this
page's form, a homomorphism flat at one point is flat, at a fixed locator: none has been read. D.
Robert's Proposition B.1.4, third item (p. 86), states a different form (for $G'$ reduced, $f$ is
faithfully flat if and only if it is surjective, and flat if and only if $f(G^\circ) = G'^\circ$),
and its proof (p. 87) argues "by generic flatness and transitivity", not by translations.

## Sources

- D. Robert, *Theory of abelian varieties and their moduli spaces*, draft book (version of 7 March
  2023), <https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/books/avtheory.pdf>:
  Proposition B.1.4, third item, p. 86, and its proof, p. 87 ("by generic flatness and
  transitivity").
- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Groupoid Schemes, Lemma 39.6.2 (Tag 047H), for the translations of a group scheme.
