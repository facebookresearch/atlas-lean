# Site characterisation of punctual local connectedness

Let $p:\mathcal E\to\mathbf{Set}$ be a bounded geometric morphism. It is punctually
locally connected if and only if $\mathcal E$ admits a connected and locally connected
small site of definition $(\mathcal C,J)$ in which every object has a point $1\to U$.
Thus the site has a terminal object, each covering sieve is a nonempty connected full
subcategory of $\mathcal C/U$, and every object has a map from the terminal object.

No subcanonicity or finite-product condition is imposed on the site. This is a bounded
Set-topos criterion, not a relative-base extension.

## Depends on

- [Connected and locally connected site](connected-and-locally-connected-site.md)
- [Category of sheaves on a site](../../../sites-and-sheaves/limits-and-colimits-of-sheaves/sheaf-category.md)
- [Equivalence of categories](../../../categories-and-functors/equivalence-of-categories.md)
- [Bounded geometric morphism](../connectedness-properties-of-geometric-morphisms/bounded-geometric-morphism.md)
- [Punctually locally connected geometric morphism](../../cohesion/punctual-local-connectedness/punctually-locally-connected-geometric-morphism.md)

## Proof depends on

- [Site criterion for connected local connectedness](connected-locally-connected-iff-site.md)

## Proof idea

Every nonzero sheaf on this point-bearing site has a global point: a section over $U$
restricts along $1\to U$ to a section over $1$. This gives the canonical points-to-pieces
epimorphism over Set.

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, TAC 25 (2011), 51–63,
  Proposition 1.4 and its proof.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
