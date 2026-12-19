# Niyogi-Smale-Weinberger homology inference from random samples

If points are sampled densely from a compact submanifold with positive reach, the union of small balls around them deformation retracts onto the manifold, and an explicit sample size makes this happen with high probability.

**Theorem (Niyogi–Smale–Weinberger).** Let $M\subset\mathbb R^N$ be a compact $k$-dimensional submanifold with condition number $1/\tau$ (reach $\tau>0$), and for a finite set $\bar x\subset M$ and $\varepsilon>0$ let $U=\bigcup_{x\in\bar x}B_\varepsilon(x)$ be the union of open Euclidean balls.

1. (deterministic; Proposition 3.1) If $\varepsilon<\sqrt{3/5}\,\tau$ and $\bar x$ is $\varepsilon/2$-dense in $M$, then $U$ deformation retracts onto $M$; in particular $H_*(U)\cong H_*(M)$.
2. (sampling; Theorem 3.1) Let $\bar x=\{x_1,\dots,x_n\}$ be drawn i.i.d. from the uniform (normalized volume) measure on $M$, let $0<\varepsilon<\tau/2$ and $\delta\in(0,1)$, and set $\theta_1=\arcsin(\varepsilon/(8\tau))$, $\theta_2=\arcsin(\varepsilon/(16\tau))$,

$$
\beta_1=\frac{\operatorname{vol}(M)}{\cos^k(\theta_1)\operatorname{vol}(B^k_{\varepsilon/4})},\qquad\beta_2=\frac{\operatorname{vol}(M)}{\cos^k(\theta_2)\operatorname{vol}(B^k_{\varepsilon/8})},
$$

with $B^k_r$ the $k$-dimensional ball of radius $r$. If $n>\beta_1\big(\log\beta_2+\log\frac1\delta\big)$, then with probability at least $1-\delta$ the union $U$ deformation retracts onto $M$.
3. (computation) Whenever $U$ deformation retracts onto $M$, the Čech complex of the balls $\{B_\varepsilon(x)\}_{x\in\bar x}$, i.e. the nerve of this cover, is homotopy equivalent to $U$ by the nerve theorem (finite intersections of balls are convex), hence to $M$; so its homology, computable from pairwise and higher intersections of balls, equals $H_*(M)$.

## Expansion

Use the reach to show that the nearest-point projection $\pi:U\to M$ is well defined when $\varepsilon<\tau$, and that for $\varepsilon<\sqrt{3/5}\,\tau$ and an $\varepsilon/2$-dense sample the fiber $\pi^{-1}(p)\cap U$ is star-shaped about $p$; the straight-line homotopy to $\pi$ gives the deformation retraction. For sampling, lower bound the volume of $M\cap B_r(p)$ for $r\le\tau/2$ by $\cos^k(\arcsin(r/(2\tau)))\operatorname{vol}(B^k_r)$ using the reach, use, as in the source, a cover of $M$ by at most $\beta_2$ balls of radius $\varepsilon/4$ around a maximal packing of disjoint $\varepsilon/8$-balls, and each such $\varepsilon/4$-ball is hit by a sample point with probability at least $1/\beta_1$. A union bound over the cover then shows that every cover ball contains a sample point, making the sample $\varepsilon/2$-dense, with probability at least $1-\beta_2(1-1/\beta_1)^n\ge1-\delta$. The range $\varepsilon<\tau/2$ comes from the volume estimate; it lies inside the deterministic range.

## Depends on

- [Nerve theorem for good covers](../../../../Topology/algebraic-topology/topological-data-analysis/persistence-stability-and-filtrations/nerve-theorem.md)

## Proof depends on

- [Nerve theorem for good covers](../../../../Topology/algebraic-topology/topological-data-analysis/persistence-stability-and-filtrations/nerve-theorem.md)

## Sources

- P. Niyogi, S. Smale and S. Weinberger, *Finding the homology of submanifolds with high confidence from random samples*, Discrete and Computational Geometry 39(1–3) (2008), Propositions 3.1–3.2 and Theorem 3.1. <https://doi.org/10.1007/s00454-008-9053-2>
