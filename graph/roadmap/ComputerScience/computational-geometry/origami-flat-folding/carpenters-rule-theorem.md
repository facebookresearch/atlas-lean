# Carpenter's rule theorem

Every simple polygonal arc in the plane can be straightened, and every simple polygon convexified, by a continuous motion that keeps all bar lengths, never self-intersects, and is strictly expansive: no vertex distance decreases, and every distance that is not forced to stay constant increases.

**Theorem (Connelly, Demaine and Rote, 2000; journal version 2003).** A *simple polygonal arc* is a sequence of points $p_0, \dots, p_m$ of $\mathbb{R}^2$ ($m \ge 1$) such that the closed *bars* $[p_{i-1}, p_i]$ have positive length, consecutive bars meet only in their common endpoint, and non-consecutive bars are disjoint; a *simple polygonal cycle* is a simple polygon $p_0, \dots, p_{m-1}$ ($m \ge 3$) with bars $[p_{i-1}, p_i]$, indices modulo $m$. A *motion* of such a linkage $C$ is a continuous family $C_t = (p_0(t), \dots)$, $t \in [0,1]$, with $C_0 = C$, along which every bar keeps its length; it is *proper* if every $C_t$ is simple. Two vertices are *joined by a straight chain at time $t$* if a subchain of $C_t$ connecting them has all its vertices on a line in their order along the chain (a single bar counts). Then every simple polygonal arc $C$ has a piecewise-differentiable proper motion with $C_1$ contained in a line, and every simple polygonal cycle $C$ has a piecewise-differentiable proper motion with $C_1$ convex, such that the motion is *strictly expansive*: for all vertices $u \ne v$ and all $0 \le s < t \le 1$,

$$
\|u(t) - v(t)\| \ge \|u(s) - v(s)\|, \quad \text{with equality only if } u, v \text{ are joined by a straight chain at time } s \text{ or } C_s \text{ is a convex cycle.}
$$

In particular no simple polygonal arc or cycle in the plane is locked. The exceptions in the equality clause are forced: two vertices joined by a straight chain are already at maximal distance, so straight subchains present at time $0$, or straightened later, stay rigid, and a convex cycle, for instance a triangle, admits only rigid expansive motions (by Cauchy's arm lemma), so its motion is constant up to isometry. The source states the result for finite collections of disjoint arcs and cycles, which are brought to a configuration where every component not enclosed by a cycle is straight or convex; for a single arc or cycle its two main theorems coincide.

## Expansion

Expansive motions are automatically proper: if no vertex distance decreases, then no distance between points on bars decreases either (a point of a triangle stays at least as far from a point that moves away from two of its vertices), so no self-intersection can arise. Straight vertices are removed by coalescing straight subchains into single bars, and the construction is applied again by induction whenever a vertex becomes straight. For the reduced linkage, consider the framework with the bars and with *struts*, which may only lengthen, between all other pairs of vertices; a strictly expansive infinitesimal motion exists by linear programming duality unless there is a nonzero equilibrium stress that is nonpositive on all struts.

Such a stress is excluded with the Maxwell–Cremona correspondence: a stress on a planar framework lifts to a polyhedral terrain in which struts, carrying nonpositive stress, can only become valleys; examining the region where the lift attains its maximum and its boundary vertices yields a contradiction with planarity and non-convexity. The infinitesimal motion is chosen as the unique optimum of a strictly convex program over the expansion cone, which depends smoothly on the configuration; integrating this vector field gives a piecewise-differentiable motion, which continues until the arc is straight or the cycle convex, since the enclosed area and all non-rigid distances grow and stay bounded.

Key unstated prerequisites needed before this node is ready for formalization:

- Infinitesimal motions and equilibrium stresses of bar-and-strut frameworks, and linear programming duality
- The Maxwell–Cremona correspondence between stresses of planar frameworks and polyhedral liftings
- Cauchy's arm lemma, and existence and uniqueness for ordinary differential equations with smooth right-hand side

## Depends on

- [Simple polygons](../polygons-and-triangulations/simple-polygons.md)

## Proof depends on

- [Simple polygons](../polygons-and-triangulations/simple-polygons.md)
- [Equilibrium stresses](../../../Geometry/discrete-geometry/part-04/rigidity-of-bar-joint-frameworks/is-equilibrium-stress.md)

## Sources

- R. Connelly, E. D. Demaine and G. Rote, "Straightening polygonal arcs and convexifying polygonal cycles", *Discrete & Computational Geometry* 30(2) (2003), 205–239, [https://doi.org/10.1007/s00454-003-0006-7](https://doi.org/10.1007/s00454-003-0006-7) (Theorems 1 and 2 and the definitions of expansive and strictly expansive motions, Section 1).
- R. Connelly, E. D. Demaine and G. Rote, "Straightening polygonal arcs and convexifying polygonal cycles", *Proceedings of the 41st IEEE Symposium on Foundations of Computer Science* (FOCS 2000), 432–442, [https://doi.org/10.1109/sfcs.2000.892131](https://doi.org/10.1109/sfcs.2000.892131) (conference version).
