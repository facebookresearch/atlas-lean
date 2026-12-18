# Continuity from comparison at one fixed point

Let $C$ be a nonempty closed subset of a Banach space, $\Lambda$ a subset of a Banach space and $K_\lambda:C\to C$ a family indexed by $\lambda\in\Lambda$.

The uniform contraction principle concerns the following family. With a uniform one-step contraction bound $\theta$ and pointwise continuous dependence on the parameter, each $K_\lambda$ has a unique fixed point $x(\lambda)\in C$. For every $\lambda,\eta\in\Lambda$,

$$\|x(\lambda)-x(\eta)\|\le\frac{\|K_\lambda(x(\eta))-K_\eta(x(\eta))\|}{1-\theta}.$$

In particular $\lambda\mapsto x(\lambda)$ is continuous. The numerator only compares the two maps at the single point $x(\eta)$; it need not be a uniform bound over $C$.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Uniform contraction family](one-step-and-mixed-composition-bounds.md)
- [The fixed point of a contracting map](fixed-point.md)

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](exists-fixed-point-in-complete-invariant-set.md)
- [Banach's fixed-point theorem: uniqueness](fixed-point-unique.md)
- [Distance to a fixed point from one displacement](distance-to-a-fixed-point-from-one-displacement.md): apply the estimate to $K_\lambda$ with test point $x(\eta)=K_\eta(x(\eta))$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=280), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §9.4, Theorem 9.11, p. 268, and the comparison inequality at the start of p. 269.
