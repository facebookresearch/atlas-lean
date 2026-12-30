# A finite morphism of curves has constant degree

Let $k$ be a field and $f \colon X \to Y$ a finite morphism of curves over $k$ (proper, smooth of
relative dimension $1$ and geometrically irreducible $k$-schemes). Then $f$ is flat, and there is
a natural number $d$ such that the rank of $f$ (`Scheme.Hom.finrank`) is $d$ at every point of $Y$.

## Depends on

- [Flat morphisms of schemes](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md), for the flatness of $f$

## Proof depends on

- [Dimension of a scheme smooth of relative dimension $n$](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/topological-krull-dim-le.md)
  and [Nonempty smooth schemes over a field have Krull dimension at least the relative dimension](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/le-topological-krull-dim.md):
  $X$ and $Y$ are irreducible, hence nonempty, and have dimension $1$.
- [Stalks of smooth schemes over a regular ring are regular](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-regular-local-ring-stalk-of-smooth.md)
  and [Regular local rings of dimension at most one are normal domains](../../../../RingTheory/local-rings/regular-local-rings/is-domain-and-is-integrally-closed-of-ri.md):
  a field is a regular ring, so the local rings of $X$ and $Y$ are regular of dimension at most
  $1$. They are integrally closed domains: $X$ is reduced and $Y$ is normal. Being irreducible,
  reduced and proper over $k$, both are curves in the sense of varieties.
- [Finite morphisms are the proper locally quasi-finite morphisms](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md):
  the fibres of $f$ are finite and discrete. The irreducible one-dimensional $X$ is not discrete,
  so it is not a single fibre, and $f$ is nonconstant.
- [Nonconstant morphisms of curves with normal target are flat](nonconstant-morphism-to-normal-curve-is-flat.md):
  $f$ is flat.
- [Local finite presentation over a locally noetherian base](../../../schemes-and-morphisms/properties-of-morphisms/finiteness-presentation-and-separatedness/local-finite-presentation-over-a-locally-noetherian-base.md):
  $f$ is finite, hence locally of finite type, and $Y$ is locally noetherian, being of finite
  type over $k$. So $f$ is locally of finite presentation.
- [The rank of a finite flat morphism locally of finite presentation is locally constant](../../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphisms-and-their-rank/is-locally-constant-finrank.md):
  the rank of $f$ is a locally constant function on $Y$. Being irreducible, $Y$ is connected, and
  each level set of the rank is open and closed, so the rank takes a single value $d$ on the
  nonempty $Y$.

## Sources

- The Stacks project, Lemma 53.2.3 (Tag 0CCK), <https://stacks.math.columbia.edu/tag/0CCK>.
- R. Vakil, *The Rising Sea: Foundations of Algebraic Geometry*, draft of October 21, 2025, <https://math.stanford.edu/~vakil/216blog/FOAGoct2125public.pdf>, Proposition 16.3.5 and Definition 16.3.6, p. 469: for a finite morphism
  $\pi \colon C \to C'$ with $C'$ a regular Noetherian scheme of pure dimension $1$ and $C$ a
  Noetherian scheme of pure dimension $1$ with no embedded points, $\pi_* \mathcal{O}_C$ is
  locally free of finite rank; for an irreducible $C'$, the degree of $\pi$ is defined as the rank
  of that locally free sheaf.
