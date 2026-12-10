# Gauss’s lemma on the domain of the exponential

Let $M$ be a finite-dimensional Hausdorff, second-countable smooth Riemannian manifold without boundary, $p\in M$ and $E=E_p$ its Levi–Civita exponential on the time-one domain $D_p$. Identify the tangent of $T_pM$ at any vector with $T_pM$ by translation. For $v\in D_p$, $w\in T_pM$,

$$g_{E(v)}(dE_v v,dE_v w)=g_p(v,w).$$

In particular $\|dE_v v\|=\|v\|$, and $w\perp v$ implies $dE_v w\perp dE_v v$. The formula holds even at a singular differential: other pairings need not be preserved. Along the entire ray segment it gives $g_{E(tv)}(dE_{tv}v,dE_{tv}w)=g_p(v,w)$ for $0\le t\le1$.

## Proof

Vary the launch velocity: $F(t,s)=E(t(v+sw))$. Openness and star-shapedness supply a neighbourhood of $[0,1]\times\{0\}$ where this expression is smooth. Put $T=\partial_tF$ and $S=\partial_sF$, fields along $F$. In target coordinates the difference $D_tS-D_sT$ has the mixed ordinary partials as its derivative terms and $\Gamma^k_{ij}(T^iS^j-S^iT^j)$ as its connection terms. Both differences vanish. For the first, apply symmetry of ordinary mixed partials to each scalar coordinate of $F$ near the parameter point: multiply the component by a smooth cutoff supported in this coordinate patch in the parameter plane and equal to one near the point, then extend by zero. For the second, zero torsion gives $\Gamma^k_{ij}=\Gamma^k_{ji}$ in a coordinate frame. This computation requires no immersion. Metric compatibility gives the product rule for the pulled-back metric: the coordinate identity for the derivatives of $g_{ij}$, applied along $F$, absorbs the connection terms from differentiating the two fields.

Each $t$-curve is the geodesic with initial velocity $v+sw$. Thus $D_t T=0$ and $g(T,T)=\|v+sw\|^2$ at every $t$, by the product rule. It follows that

$$\partial_t g(T,S)=g(T,D_tS)=g(T,D_sT)=\tfrac12\partial_s g(T,T)=g_p(v+sw,w).$$

All members of the family start at $p$, hence $S(0,s)=0$. Integrating in $t$ and taking $(t,s)=(1,0)$ gives the asserted pairing because the two tangent vectors there are $dE_v v$ and $dE_v w$. Apply it at $tv$ and cancel $t$ when $0<t\le1$; continuity gives the along-ray identity also at $t=0$.

## Depends on

- [The exponential on its time-one domain](../normal-coordinates/time-one-domain.md)

## Proof depends on

- [Metric compatibility and zero torsion of the canonical connection](../../levi-civita-connection/canonical-connection-laws.md)
- [Symmetry of ordinary mixed partials](../../../../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, Proposition 16.7 (p. 451) for interchange along a surface, and Proposition 16.9 (p. 454) for the pairing without a normal-chart restriction.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011 author manuscript, Lemma 2.45 (pp. 108–109): an embedded-manifold orthogonality result for a constant-norm variation with the radius hypothesis of Theorem 2.44.
- [Tau Ceti, Hopf–Rinow roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/Completed/HopfRinow/README.md#layer-2-normal-neighbourhoods-the-gauss-lemma-and-minimizing-geodesics), layer 2.
