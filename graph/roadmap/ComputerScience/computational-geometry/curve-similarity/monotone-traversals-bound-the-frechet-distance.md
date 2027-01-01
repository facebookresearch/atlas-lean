# Monotone traversals bound the Fréchet distance

Let $\pi,\sigma:[0,1]\to\mathbb R^d$ be continuous curves and let $\alpha,\beta:[0,1]\to[0,1]$ be continuous nondecreasing maps with $\alpha(0)=\beta(0)=0$ and $\alpha(1)=\beta(1)=1$. If $\|\pi(\alpha(t))-\sigma(\beta(t))\|\le\delta$ for every $t\in[0,1]$, then the [Fréchet distance](frechet-distance-of-curves.md) satisfies $d_F(\pi,\sigma)\le\delta$.

The maps $\alpha$ and $\beta$ may be constant on subintervals, so they need not be reparameterizations; the statement says that such monotone traversals still bound the Fréchet distance.

## Depends on

- [Fréchet distance of curves](frechet-distance-of-curves.md): curves, reparameterizations and the Fréchet distance.

## Proof depends on

- [Continuity on a compact uniform space implies uniform continuity](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md): a continuous map on a compact metric space is uniformly continuous, applied to $\pi$ and $\sigma$ on the compact interval $[0,1]$ (Mathlib, `isCompact_Icc`).
- A strictly increasing map is injective (Mathlib, `StrictMono.injective`); the triangle inequality for distances ([Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md); Mathlib, `dist_triangle`); and a real number below $\delta+\varepsilon$ for every $\varepsilon>0$ is at most $\delta$ (Mathlib, `le_of_forall_pos_lt_add`).
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): the intermediate value theorem, for the surjectivity of a continuous strictly increasing map of $[0,1]$ fixing $0$ and $1$.
- [Curve Reparameterization](curve-reparameterization.md): reparameterizations are the continuous bijections of $[0,1]$ fixing both endpoints.
- [Frechet Leash Length le iff](frechet-leash-length-le-iff.md): the leash length of a pair is at most $c$ when every synchronous distance is at most $c$.
- [Continuous Frechet Distance le](continuous-frechet-distance-le.md): every admissible pair of reparameterizations bounds the Fréchet distance from above.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
