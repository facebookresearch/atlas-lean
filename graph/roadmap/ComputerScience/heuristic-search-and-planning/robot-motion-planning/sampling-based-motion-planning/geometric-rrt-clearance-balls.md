# Clearance balls along a geometric RRT path

Consider geometric RRT with free set $F\subseteq[0,1]^d$, start $s$, open goal ball $B_g(t)\subseteq F$
and steering distance $\eta>0$. Take a continuous path $\pi:[0,T]\to F$ of finite Euclidean length
from $s$ to the **centre** $t$, where $T\ge 0$. Its clearance $c$ is the largest radius for which
$B_c(\pi(u))\subseteq F$ at every $u\in[0,T]$. Require $c>0$.

Set $\nu=\min\{c,g,\eta\}$ and $r=\nu/5$. Let $m\ge 0$ be an integer.
For points $x_0=s,\ldots,x_m=t$ in order along $\pi$
with $\|x_{i+1}-x_i\|_2\le r$ for $0\le i<m$, the sequence of clearance balls is

$$
D_i=B_r(x_i),\qquad 0\le i\le m.
$$

Here $m$ counts transitions, not balls. A sequence with $m=0$ has just the start, which must then equal $t$.

## Depends on

- [Geometric RRT with uniform cube samples](geometric-rrt.md)
- [Path Problem](../configuration-spaces-for-motion-planning/path-problem.md)
- [Solution of a path problem](../configuration-spaces-for-motion-planning/is-solution.md)
- [Robustly feasible path problem](../planner-completeness-notions/robustly-feasible.md)
- [Is Robust Path](../../../not-yet-classified/robust-feasibility/is-robust-path.md)
- [Path Length](../../../not-yet-classified/robust-feasibility/path-length.md)

## Proof depends on

None.

## Sources

- M. Kleinbort, K. Solovey, Z. Littlefield, K. E. Bekris and D. Halperin, *Probabilistic completeness of RRT for geometric and kinodynamic planning with forward propagation*, [arXiv:1809.07051v2](https://arxiv.org/pdf/1809.07051v2) (31 May 2022, version read), §III.A, pp. 2–3 (balls, trajectory and clearance), §III.B, p. 3, first two paragraphs and Figure 1 (endpoint, length, radii and successive centre distances). Journal edition: [IEEE Robotics and Automation Letters 4(2), 2019](https://doi.org/10.1109/LRA.2018.2888947) (not read; unverified).
