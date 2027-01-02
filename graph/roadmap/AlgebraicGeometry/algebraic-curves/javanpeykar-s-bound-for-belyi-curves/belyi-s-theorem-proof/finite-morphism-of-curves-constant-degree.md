# A finite morphism of curves has constant degree

Let $k$ be a field and $f \colon X \to Y$ a finite morphism of curves over $k$ (proper, smooth of
relative dimension $1$ and geometrically irreducible $k$-schemes). Then $f$ is flat, and there is
a natural number $d$ such that the rank of $f$ (`Scheme.Hom.finrank`) is $d$ at every point of $Y$.

## Depends on

- [Flat morphisms of schemes](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md), for the flatness of $f$

## Proof depends on

- [Dimension of a scheme smooth of relative dimension $n$](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/topological-krull-dim-le.md)
  and [Nonempty smooth schemes over a field have Krull dimension at least the relative dimension](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/le-topological-krull-dim.md): the dimension of $X$ and $Y$.
- [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../../../../RingTheory/local-rings/height-equals-dimension-localization.md):
  on an affine chart, a local ring of $X$ or $Y$ has dimension at most that of the scheme.
- [Stalks of smooth schemes over a regular ring are regular](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-regular-local-ring-stalk-of-smooth.md)
  and [Regular local rings of dimension at most one are normal domains](../../../../RingTheory/local-rings/regular-local-rings/is-domain-and-is-integrally-closed-of-ri.md): normality of $X$ and $Y$.
- [Finite morphisms are the proper locally quasi-finite morphisms](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md): $f$ is nonconstant.
- [Nonconstant morphisms of curves with normal target are flat](nonconstant-morphism-to-normal-curve-is-flat.md): flatness of $f$.
- [Hilbert basis theorem: a polynomial ring over a commutative Noetherian ring is Noetherian](../../../../RingTheory/noetherian-and-artinian-rings/hilbert-basis-theorem.md):
  $Y$ is locally noetherian, finitely generated $k$-algebras being quotients of polynomial rings.
- [Local finite presentation over a locally noetherian base](../../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/local-finite-presentation-over-a-locally-noetherian-base.md): local finite presentation of $f$.
- [The rank of a finite flat morphism locally of finite presentation is locally constant](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphisms-and-their-rank/is-locally-constant-finrank.md): local constancy of the rank.

## Sources

- The Stacks project, Lemma 53.2.3 (Tag 0CCK), <https://stacks.math.columbia.edu/tag/0CCK>: the
  flatness of $f$.
- R. Vakil, *The Rising Sea: Foundations of Algebraic Geometry*, draft of October 21, 2025, <https://math.stanford.edu/~vakil/216blog/FOAGoct2125public.pdf>, Proposition 16.3.5 and Definition 16.3.6, p. 469.
