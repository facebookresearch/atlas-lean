# Geometrically shrinking regions are nonempty

Let $(P_{h,i})$ be a [tree of coverings](trees-of-coverings/tree-of-coverings.md) of a measurable space $\mathcal X$
whose regions [shrink geometrically](geometrically-shrinking-regions.md) for a [dissimilarity](dissimilarity.md) $\ell$
with constants $\nu_1$, $\rho$ and $\nu_2$. Then every region $P_{h,i}$ is nonempty.

## Proof

By condition 2, $P_{h,i}$ contains the point $x^\circ_{h,i}$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 4.1, Assumption A1(b), which gives each region a
  point $x^\circ_{h,i}$; the nonemptiness is immediate from it.

## Depends on

- [Tree of coverings](trees-of-coverings/tree-of-coverings.md)
- [Dissimilarity](dissimilarity.md)
- [Geometrically shrinking regions](geometrically-shrinking-regions.md)
