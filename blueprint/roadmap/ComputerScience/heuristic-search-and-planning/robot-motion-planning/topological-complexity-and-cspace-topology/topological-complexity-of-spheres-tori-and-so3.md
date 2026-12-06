# Topological complexity of spheres, tori, and SO(3)

Under Farber's unreduced convention, the topological complexities of fundamental robotic configuration manifolds are exact: $\mathrm{TC}(S^n) = 2$ for odd $n \ge 1$ and $\mathrm{TC}(S^n) = 3$ for even $n \ge 2$, $\mathrm{TC}(T^k) = k + 1$ for $k$-joint revolute tori, and $\mathrm{TC}(\mathrm{SO}(3)) = 4$ for 3D rigid-body orientations.

For every positive integer $n \ge 1$ and $k \ge 1$:

1. **Spheres.**

    $$
    \mathrm{TC}(S^n) = \begin{cases} 2 & \text{if } n \ge 1 \text{ is odd}, \\ 3 & \text{if } n \ge 2 \text{ is even}. \end{cases}
    $$

2. **Revolute joint tori ($T^k = (S^1)^k$).**

    $$
    \mathrm{TC}(T^k) = k + 1.
    $$

3. **Three-dimensional rotation group.**

    $$
    \mathrm{TC}(\mathrm{SO}(3)) = 4,
    $$

    proving that any deterministic motion planner for 3D rigid-body orientation requires at least four continuous regimes.

**Proof.** For $S^n$, let $u \in H^n(S^n; \mathbb{Q})$ generate the top cohomology and set $z = 1 \otimes u - u \otimes 1 \in \ker(\smile)$. Then $z \ne 0$ gives $\mathrm{TC}(S^n) \ge 2$; when $n$ is even, the Koszul sign rule gives $z^2 = -2(u \otimes u) \ne 0$, forcing $\mathrm{TC}(S^n) \ge 3$. For the upper bounds: since $S^n$ is covered by two contractible hemispheres (punctured spheres), $\operatorname{cat}(S^n) = 2$, so the category bound gives $\mathrm{TC}(S^n) \le 2\operatorname{cat}(S^n) - 1 = 3$ for all $n \ge 1$ (settling even $n$). When $n$ is odd, $S^n$ carries a nowhere-vanishing unit tangent vector field $v(x)$; taking shortest great-circle arcs on $U_1 = \{(x, y) : x \ne -y\}$ and, on $U_2 = \{(x, y) : x \ne y\}$, the shortest arc from $x$ to $-y$ followed by the half great circle $t \mapsto -\cos(\pi t)\,y + \sin(\pi t)\,v(y)$ from $-y$ to $y$, yields $\mathrm{TC}(S^n) = 2$. For $T^k$, repeated product subadditivity gives $\mathrm{TC}(T^k) \le k(\mathrm{TC}(S^1) - 1) + 1 = k + 1$, while the product $\prod_{j=1}^k (1 \otimes u_j - u_j \otimes 1) \ne 0$ in $H^*(T^k \times T^k; \mathbb{Q})$ gives $\mathrm{TC}(T^k) \ge k + 1$. For $\mathrm{SO}(3)$, since $\mathrm{SO}(3)$ is a connected Lie group diffeomorphic to $\mathbb{R}P^3$, the group and dimension bounds give

$$
\mathrm{TC}(\mathrm{SO}(3)) = \operatorname{cat}(\mathbb{R}P^3) \le \dim(\mathbb{R}P^3) + 1 = 4.
$$

For the lower bound, in $H^*(\mathbb{R}P^3; \mathbb{F}_2) = \mathbb{F}_2[\alpha]/(\alpha^4)$ the generator $\alpha \in H^1(\mathbb{R}P^3; \mathbb{F}_2)$ gives the zero-divisor $w = 1 \otimes \alpha + \alpha \otimes 1 \in \ker(\smile)$ whose cube in characteristic $2$ is

$$
w^3 = \alpha^3 \otimes 1 + \alpha^2 \otimes \alpha + \alpha \otimes \alpha^2 + 1 \otimes \alpha^3 \ne 0,
$$

so $\operatorname{zcl}_{\mathbb{F}_2}(\mathbb{R}P^3) \ge 3$ and hence $\mathrm{TC}(\mathrm{SO}(3)) \ge 4$.

## Depends on

- [Lusternik–Schnirelmann category, dimension, and product bounds for topological complexity](lusternik-schnirelmann-category-and-dimension-bounds-for-tc.md)
- [Zero-divisor cup-length lower bound for topological complexity](zero-divisor-cup-length-lower-bound-for-tc.md)

## Proof depends on

- [Lusternik–Schnirelmann category, dimension, and product bounds for topological complexity](lusternik-schnirelmann-category-and-dimension-bounds-for-tc.md)
- [Zero-divisor cup-length lower bound for topological complexity](zero-divisor-cup-length-lower-bound-for-tc.md)

## Sources

- M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry 29(2) (2003), 211–221, [doi:10.1007/s00454-002-0760-9](https://doi.org/10.1007/s00454-002-0760-9), Theorems 8, 12 and 13: topological complexity of spheres and tori.
- M. Farber, *Instabilities of robot motion*, Topology and its Applications 140 (2004), 245–266, [doi:10.1016/j.topol.2003.07.011](https://doi.org/10.1016/j.topol.2003.07.011), arXiv:cs/0205015, Lemma 8.2 and the proof of Theorem 8.1: $\mathrm{TC}(\mathrm{SO}(3)) = \operatorname{cat}(\mathrm{SO}(3)) = 4$.
- M. Farber, *Invitation to Topological Robotics*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2008, [doi:10.4171/054](https://doi.org/10.4171/054), topological complexity of spheres, tori, and $\mathrm{SO}(3)$.
