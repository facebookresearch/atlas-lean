# Biagini–Frittelli extension of the Namioka–Klee theorem

Let $L$ be a Fréchet lattice and let $\rho:L\to\mathbb{R}\cup\{+\infty\}$ be convex and monotone decreasing. Write $\operatorname{dom}(\rho)=\{X\in L:\rho(X)<+\infty\}$, let $L^*$ be the [continuous dual](../../../../Topology/topological-modules/dual-space.md) for the Fréchet lattice topology, and let $L^*_+$ be its cone of positive functionals.

At every point of $\operatorname{int}(\operatorname{dom}(\rho))$, the function $\rho$ is continuous for the topology of $L$ and admits a subgradient. For every $X\in\operatorname{int}(\operatorname{dom}(\rho))$,

$$
\rho(X)=\max_{Q\in L^*_+}\bigl(Q(-X)-\alpha(Q)\bigr),\qquad
\alpha(Q)=\sup_{Z\in L}\bigl(Q(-Z)-\rho(Z)\bigr),\quad Q\in L^*.
$$

The penalty $\alpha$ is convex and lower semicontinuous for the [weak topology](../../../../Topology/topological-modules/weak-star-topology.md) $\sigma(L^*,L)$.

## Depends on

- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)
- [Weak-star topology on the continuous dual](../../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

None.

## Expansion

- Define a Fréchet lattice: a vector lattice $L$ with a complete metrizable locally convex topology that has a base of neighbourhoods of $0$ made of solid sets, a set $U$ being solid when $x\in U$ and $|y|\le|x|$ imply $y\in U$ (used without definition in Biagini, Fouque, Frittelli and Meyer-Brandis, 2020, Appendix A.2, Theorem A.2).
- Prove that a convex, monotone decreasing function on a Fréchet lattice has the continuity, subdifferentiability and positive-functional maximum representation above on the interior of its domain (stated without proof in Biagini, Fouque, Frittelli and Meyer-Brandis, 2020, Appendix A.2, Theorem A.2).

## Sources

- F. Biagini, J.-P. Fouque, M. Frittelli and T. Meyer-Brandis, “On fairness of systemic risk measures”, *Finance and Stochastics* 24(2) (2020), 513–564, <https://doi.org/10.1007/s00780-020-00417-4>; open-access version of record: <https://link.springer.com/content/pdf/10.1007/s00780-020-00417-4.pdf>: Appendix A.2, Theorem A.2, which it attributes to Theorem 1 of S. Biagini and M. Frittelli (2009).
