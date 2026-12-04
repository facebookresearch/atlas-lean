# A localic gros topos that is not hyperconnected

Let $\mathcal C_L$ be a small full subcategory of locales containing the terminal locale and
closed under open sublocales. Assume that for every $Y\in\mathcal C_L$ its canonical
$\operatorname{Sh}(Y)\to\mathbf{Set}$ is locally connected. Give $\mathcal C_L$ the
open-cover topology: covering open sublocales have join equal to the whole locale.

If $\mathcal C_L$ contains a locale $X$ with connected canonical
$\operatorname{Sh}(X)\to\mathbf{Set}$ and no point $1\to X$, then
$p:\operatorname{Sh}(\mathcal C_L,J_L)\to\mathbf{Set}$ is connected, locally connected
and local, but not hyperconnected, and hence not punctually locally connected.

The connected/local-connected locale hypotheses are expressed through their canonical
sheaf morphisms. Locale covers use joins of opens, not pointwise surjectivity on a
nonexistent set of points of $X$; this is not the topological gros construction.

## Depends on

- [Sheaf topos of a locale over sets](../sheaves-on-a-locale.md)
- [Geometric morphism](../connectedness-properties-of-geometric-morphisms/geometric-morphism.md)
- [Grothendieck topology](../../../sites-and-sheaves/grothendieck-topology.md)
- [Connected geometric morphism](../connectedness-properties-of-geometric-morphisms/connected-geometric-morphism.md)
- [Locally connected geometric morphism](../connectedness-properties-of-geometric-morphisms/essential-and-locally-connected-geometric-morphisms.md)
- [Local geometric morphism](../connectedness-properties-of-geometric-morphisms/local-geometric-morphism.md)
- [Hyperconnected geometric morphism](../connectedness-properties-of-geometric-morphisms/hyperconnected-geometric-morphism.md)
- [Punctually locally connected geometric morphism](../../cohesion/punctual-local-connectedness/punctually-locally-connected-geometric-morphism.md)

## Proof depends on

## Proof idea

The support of the representable sheaf $\mathcal C_L(-,X)$ is a nonzero proper
subterminal object, obstructing hyperconnectedness.

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, TAC 25 (2011), 51–63,
  the locale contrast after Example 1.5, the paragraph after the proof of Lemma 3.1,
  and the non-implications after Theorem 3.4.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §IX.5, for locale sheaf coverage by joins of opens.
