# Traversals of polygonal curves along a walk

Let $p=(p_1,\dots,p_n)$ and $q=(q_1,\dots,q_m)$ be sequences of points in $\mathbb R^d$ with $n,m\ge1$. Let $\pi_p:[0,1]\to\mathbb R^d$ be the uniform vertex interpolation of $p$: when $n\ge2$, $\pi_p((i-1)/(n-1))=p_i$ for $i=1,\dots,n$ and $\pi_p$ is affine on each interval $[(i-1)/(n-1),i/(n-1)]$ for $1\le i<n$; when $n=1$, $\pi_p$ is the constant curve at $p_1$. Define $\pi_q$ likewise. Let $(i_0,j_0),\dots,(i_K,j_K)$ be a [walk](discrete-frechet-distance-with-simultaneous-steps.md) and $\delta=\max_k\|p_{i_k}-q_{j_k}\|$. Then there are continuous nondecreasing maps $\alpha,\beta:[0,1]\to[0,1]$ with $\alpha(0)=\beta(0)=0$, $\alpha(1)=\beta(1)=1$ and

$$
\|\pi_p(\alpha(t))-\pi_q(\beta(t))\|\le\delta\qquad(t\in[0,1]).
$$

## Depends on

- [Discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md): walks with simultaneous steps.

## Proof depends on

- [The free space of two segments is convex](../the-free-space-of-two-segments-is-convex.md): the distance between two points moving at constant speed along two segments, possibly of length zero, is convex in the parameters, so on each step it is at most its larger endpoint value.
- On each step $[t_k,t_{k+1}]$ both moving points are affine in $t$, so the distance between them is the convex free-space distance composed with an affine map, hence convex on that interval (Mathlib, `ConvexOn.comp_affineMap`, `ConvexOn.subset`), and a convex function on an interval is at most the larger of its endpoint values (Mathlib, `ConvexOn.le_max_of_mem_Icc`).
- A function continuous on each of finitely many adjacent closed intervals is continuous on their union, gluing two closed pieces at a time (Mathlib, `ContinuousOn.union_of_isClosed`), each piece being continuous as an affine segment (Mathlib, `AffineMap.lineMap_continuous`); this gives the continuity of $\pi_p$, $\pi_q$, $\alpha$ and $\beta$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
