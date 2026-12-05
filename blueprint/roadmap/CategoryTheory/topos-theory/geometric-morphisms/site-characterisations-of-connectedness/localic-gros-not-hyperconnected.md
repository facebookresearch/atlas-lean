# A localic gros topos that is not hyperconnected

Start with the open-cover site of Johnstone's Example 1.5, restricted to locally connected
spaces: $\mathcal C$ is a small full subcategory of topological spaces containing the
one-point space and closed under open subspaces. Let $X$ be a connected and locally
connected locale with no point $1\to X$.

Consider the modification of this gros site in which $X$ and its open sublocales are also
allowed as objects; denote the resulting locale-enlarged site by $(\mathcal C_X,J_X)$.
On the space objects, covers are jointly surjective families of open inclusions. On an
open sublocale $U$ of $X$, a family of open sublocales $U_i\hookrightarrow U$ covers when
$\bigvee_i U_i=U$.

Then the canonical morphism
$p:\operatorname{Sh}(\mathcal C_X,J_X)\to\mathbf{Set}$ is connected, locally connected
and local, but not hyperconnected, and hence not punctually locally connected.

This is the pointless-locale modification of the topological gros site in the source,
not a claim about an arbitrary full category of locally connected locales. Locale covers
use joins of opens rather than pointwise surjectivity on the nonexistent set of points
of $X$.

## Depends on

- [Topological gros construction](topological-gros-construction.md)
- [Sheaf topos of a locale over sets](../sheaves-on-a-locale.md)
- [Geometric morphism](../connectedness-properties-of-geometric-morphisms/geometric-morphism.md)
- [Grothendieck topology](../../../sites-and-sheaves/grothendieck-topology.md)
- [Connected geometric morphism](../connectedness-properties-of-geometric-morphisms/connected-geometric-morphism.md)
- [Locally connected geometric morphism](../connectedness-properties-of-geometric-morphisms/essential-and-locally-connected-geometric-morphisms.md)
- [Local geometric morphism](../connectedness-properties-of-geometric-morphisms/local-geometric-morphism.md)
- [Hyperconnected geometric morphism](../connectedness-properties-of-geometric-morphisms/hyperconnected-geometric-morphism.md)
- [Punctually locally connected geometric morphism](../../cohesion/punctual-local-connectedness/punctually-locally-connected-geometric-morphism.md)

## Proof depends on

- [Site criterion for connected local connectedness](connected-locally-connected-iff-site.md)
- [Bounded PLC Set-toposes are hyperconnected](../../cohesion/punctual-local-connectedness/punctually-locally-connected-toposes-over-sets.md)

## Proof idea

The support of the representable sheaf $\mathcal C_X(-,X)$ is a nonzero proper
subterminal object, obstructing hyperconnectedness. Proposition 1.6(ii) rules out punctual
local connectedness.

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, TAC 25 (2011), 51–63,
  p. 54 after Example 1.5, p. 60 after the proof of Lemma 3.1, and p. 61 after Theorem 3.4.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1994 printing,
  §VI.9, the point-object and open-cover site conventions; §IX.5, opening and (1),
  for locale sheaf coverage by joins of opens.
