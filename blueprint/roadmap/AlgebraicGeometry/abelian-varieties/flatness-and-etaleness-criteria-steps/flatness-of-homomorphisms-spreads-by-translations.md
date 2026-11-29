# Flatness of homomorphisms of group schemes spreads by translations

Let $k$ be a field and $f \colon G \to H$ a homomorphism of group schemes of finite type over $k$.
If $f$ is flat at one point of $G$, then $f$ is flat.

After base change to an algebraic closure $\bar k$, which is faithfully flat and so neither creates
nor destroys flatness, the flat locus of $f_{\bar k}$ is open
([openness of the flat locus](../../../RingTheory/not-yet-classified/is-open-set-of-flat-localization-at-prim.md))
and nonempty, so it contains a $\bar k$-point $h$. Since $f(g g') = f(g) f(g')$, left translation by
a $\bar k$-point $g$ of $G_{\bar k}$ is compatible with left translation by $f(g)$ on $H_{\bar k}$,
and both are isomorphisms, so the flat locus is stable under these translations; translating $h$
by $g h^{-1}$ puts every $\bar k$-point in it. Its complement is closed with no $\bar k$-point,
hence empty.

## Depends on

- [Group schemes over a base](group-schemes-over-a-base.md), for homomorphisms of group schemes
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md), for flatness

## Proof depends on

- [Openness of the flat locus](../../../RingTheory/not-yet-classified/is-open-set-of-flat-localization-at-prim.md),
  for the open flat locus

## Sources

- D. Robert, *Theory of abelian varieties and their moduli spaces*, draft book (version of 7 March
  2023), <https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/books/avtheory.pdf>:
  Proposition B.1.4, third item, and its proof ("by generic flatness and transitivity").
- The Stacks project, <https://stacks.math.columbia.edu>: Groupoid Schemes, Lemma 39.6.2
  (Tag 047H), for the translations of a group scheme.
