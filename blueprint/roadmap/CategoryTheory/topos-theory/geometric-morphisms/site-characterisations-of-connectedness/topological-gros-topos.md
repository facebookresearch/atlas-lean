# The topological gros topos and its locale contrast

Let $\mathcal C$ be a small full subcategory of topological spaces containing the
one-point space and closed under passage to open subspaces. Equip it with the open-cover
topology $J$: a sieve covers when it contains a jointly surjective family of open
inclusions. Write $p:\operatorname{Sh}(\mathcal C,J)\to\mathbf{Set}$ for the canonical
geometric morphism.

1. If every space in $\mathcal C$ is locally connected, $p$ is punctually locally
   connected. In particular it is connected, locally connected, local, hyperconnected and
   stably locally connected.
2. If $\mathcal C$ contains a space that is not locally connected, the topological gros
   morphism $p$ is hyperconnected and local but not locally connected.

For part 1, the full subcategory $\mathcal D$ of connected, nonempty spaces gives a
comparison equivalence $\operatorname{Sh}(\mathcal C,J)\simeq
\operatorname{Sh}(\mathcal D,J')$. Its induced covering sieves are connected and every
object has a point. The point object is included explicitly so that these are points in
$\mathcal D$, not maps from an object missing from the site.

There is a different result for locales. Let $\mathcal C_L$ be a small full subcategory of
locally connected locales containing the terminal locale and closed under open
sublocales, with the open-cover topology (the join of the covering open sublocales is the
whole locale). If it contains a connected locally connected locale $X$ with no points,
then $\operatorname{Sh}(\mathcal C_L,J_L)\to\mathbf{Set}$ is connected, locally connected
and local, but not hyperconnected and hence not PLC. The support of the sheaf
$\mathcal C_L(-,X)$ is a nonzero proper subterminal object. Localic covering is defined by
joins of opens, not surjectivity on a nonexistent set of points of $X$.

## Depends on

- [Locally connected sites](locally-connected-site.md)
- [Geometric morphism](../connectedness-properties-of-geometric-morphisms/geometric-morphism.md)
- [Essential and locally connected geometric morphisms](../connectedness-properties-of-geometric-morphisms/essential-and-locally-connected-geometric-morphisms.md)
- [Local geometric morphism](../connectedness-properties-of-geometric-morphisms/local-geometric-morphism.md)
- [Hyperconnected geometric morphism](../connectedness-properties-of-geometric-morphisms/hyperconnected-geometric-morphism.md)
- [Punctually locally connected geometric morphism](../../cohesion/punctual-local-connectedness/punctually-locally-connected-geometric-morphism.md)
- [Stably locally connected geometric morphism](../../cohesion/punctual-local-connectedness/stably-locally-connected-geometric-morphism.md)

## Proof depends on

- [Site characterisations of local connectedness](locally-connected-iff-site.md)
- [Site characterisation of punctual local connectedness](punctual-local-connectedness-sites.md)
- [Bounded PLC Set-toposes](../../cohesion/punctual-local-connectedness/punctually-locally-connected-toposes-over-sets.md)

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Example 1.5, Proposition 1.6, the paragraph following the
  proof of Lemma 3.1, and the non-implication examples following Theorem 3.4.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, §VI.9,
  for the point-object convention and open-cover site; §IX.5 for sheaves on locales.
