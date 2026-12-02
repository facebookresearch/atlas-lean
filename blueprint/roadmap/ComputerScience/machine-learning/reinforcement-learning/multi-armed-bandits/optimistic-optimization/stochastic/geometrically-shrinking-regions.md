# Geometrically shrinking regions

Let $(P_{h,i})$ be a [tree of coverings](trees-of-coverings/tree-of-coverings.md) of a measurable space $\mathcal X$ and
$\ell$ a [dissimilarity](dissimilarity.md) on $\mathcal X$, and let $\nu_1 > 0$, $0 < \rho < 1$ and $\nu_2 > 0$. The
regions *shrink geometrically* with constants $\nu_1$, $\rho$ and $\nu_2$ if, for every depth $h \ge 0$:

1. $\ell(x, y) \le \nu_1 \rho^h$ for all $x, y \in P_{h,i}$, for every $1 \le i \le 2^h$;
2. for every $1 \le i \le 2^h$ there is a point $x^\circ_{h,i} \in P_{h,i}$ with
   $B_{h,i} = B(x^\circ_{h,i}, \nu_2 \rho^h) \subseteq P_{h,i}$;
3. the balls $B_{h,i}$, $1 \le i \le 2^h$, are pairwise disjoint.

The source writes condition 1 as $\operatorname{diam}(P_{h,i}) \le \nu_1 \rho^h$, with the
[diameter](diameter-of-a-set.md) for $\ell$; it bounds $\ell$ over all pairs of points of the region, whereas the
deterministic case [bounds the diameters](../bounded-diameters.md) from the center only. The powers $\rho^h$ are read as
real powers.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 4.1, Assumption A1.

## Depends on

- [Tree of coverings](trees-of-coverings/tree-of-coverings.md)
- [Dissimilarity](dissimilarity.md)
- [Diameter of a set for a dissimilarity](diameter-of-a-set.md)
- [Open ball of a dissimilarity](open-ball-of-a-dissimilarity.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
