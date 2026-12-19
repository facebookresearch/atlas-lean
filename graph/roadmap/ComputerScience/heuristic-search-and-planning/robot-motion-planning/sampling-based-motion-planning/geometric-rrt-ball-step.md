# A geometric RRT step into the next clearance ball

Let $D_0,\ldots,D_m$ be the clearance balls along a geometric RRT path in the free set $F$,
with common radius $r$ and steering distance $\eta$. Fix $0\le i<m$.
Suppose the tree has a vertex in $D_i$ and the next sample $q$ belongs to $D_{i+1}$.
For any nearest tree vertex $u$ to $q$, whether or not $u$ lies in $D_i$,

$$
[u,q]\subseteq F \qquad\text{and}\qquad \|q-u\|_2\le 3r<\eta.
$$

The update accepts $q$ itself as the new vertex in $D_{i+1}$.

## Depends on

- [Geometric RRT with uniform cube samples](geometric-rrt.md)
- [Clearance balls along a geometric RRT path](geometric-rrt-clearance-balls.md)

## Proof depends on

- The Euclidean triangle inequality and convexity of open balls.

## Sources

- M. Kleinbort, K. Solovey, Z. Littlefield, K. E. Bekris and D. Halperin, *Probabilistic completeness of RRT for geometric and kinodynamic planning with forward propagation*, [arXiv:1809.07051v2](https://arxiv.org/pdf/1809.07051v2) (31 May 2022, version read), §III.B, p. 3, Lemma 1 (segment), its proof (distance bound and steering) and the opening of the proof of Theorem 1 (next ball). Journal edition: [IEEE Robotics and Automation Letters 4(2), 2019](https://doi.org/10.1109/LRA.2018.2888947) (not read; unverified).
- Convexity: [Mathlib, `convex_ball`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Convex.lean#L62-L63).
