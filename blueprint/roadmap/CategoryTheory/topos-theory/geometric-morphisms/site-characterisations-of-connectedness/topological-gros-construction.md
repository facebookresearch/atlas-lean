# Topological gros topos construction

Let $\mathcal C$ be a small full subcategory of topological spaces containing the
one-point space and closed under open subspaces. Give $\mathcal C$ the open-cover
Grothendieck topology: a sieve covers when it contains a jointly surjective family of
open inclusions.

The **topological gros topos** is $\operatorname{Sh}(\mathcal C,J)$ with its canonical
geometric morphism to $\mathbf{Set}$. The inverse image is the sheafification of constant
presheaves, and direct image is global sections, evaluated at the one-point object.
The construction does not assume local connectedness of all spaces in $\mathcal C$.

## Depends on

- [Grothendieck topology](../../../sites-and-sheaves/grothendieck-topology.md)
- [Geometric morphism](../connectedness-properties-of-geometric-morphisms/geometric-morphism.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §VI.9, the point object and open-cover site convention.
- P. T. Johnstone, *Remarks on punctual local connectedness*, TAC 25 (2011), 51–63,
  Example 1.5 and the topological counterexample following Theorem 3.4.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
