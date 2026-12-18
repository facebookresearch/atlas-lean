# Hirsch–Zeeman carrying simplex and 33-class classification of 3D competitive Lotka–Volterra

This node covers M. W. Hirsch's carrying-simplex theorem (1988) and M. L. Zeeman's complete classification (1993) of three-dimensional competitive Lotka–Volterra systems $\dot{x}_i = x_i (r_i - \sum_{j=1}^n a_{ij} x_j)$ with $r_i > 0$ and $a_{ij} > 0$.

1. *Carrying simplex* (Hirsch, 1988): For every $n \ge 2$, there exists a compact, unordered (in the coordinate partial order), Lipschitz invariant hypersurface $\Sigma \subset \mathbb{R}_+^n \setminus \{0\}$ homeomorphic to the $(n-1)$-simplex $\Delta^{n-1}$ via radial projection, such that every trajectory in $\mathbb{R}_+^n \setminus \{0\}$ is asymptotic to a trajectory in $\Sigma$.
2. *33-class classification in $n = 3$* (Zeeman, 1993): Restricting to the two-dimensional carrying simplex $\Sigma \cong \Delta^2$, the systems that are stable in Zeeman's sense (nondegenerate boundary fixed points and nullcline configuration) fall into exactly 33 stable nullcline equivalence classes. In 25 of them (classes 1–25) every compact limit set is a fixed point, so every trajectory converges to an equilibrium; 18 of these 25 classes have no interior equilibrium, and the other 7 have one (an interior saddle, for example). For the remaining 8 classes (26–33), Zeeman gives algebraic criteria for Hopf bifurcation of the interior equilibrium. Hopf bifurcations, and with them limit cycles on $\Sigma$, occur in each of classes 26–31, and only these six classes can carry limit cycles (as restated by Gyllenberg, Yan and Wang, 2006); in class 27 the boundary of $\Sigma$ is a heteroclinic cycle, as in May–Leonard cyclic competition.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Proof of Hirsch's carrying-simplex existence theorem for $n$-dimensional competitive Lotka–Volterra systems ($r_i > 0, a_{ij} > 0$): radial homeomorphism $\Sigma \cong \Delta^{n-1}$, unorderedness, and global attraction.
2. Combinatorial enumeration of boundary and interior fixed-point sign patterns (nullcline configurations) for $n = 3$ up to species permutation.
3. Zeeman's partition into exactly 33 stable nullcline equivalence classes, convergence of every trajectory to an equilibrium in classes 1–25 (18 of them without an interior equilibrium), and Zeeman's algebraic criteria for Hopf bifurcation in classes 26–33, with Hopf bifurcations occurring in each of classes 26–31.

## Sources

- M. W. Hirsch, "Systems of differential equations which are competitive or cooperative: III. Competing species", *Nonlinearity* 1 (1988), 51–71.
- M. L. Zeeman, "Hopf bifurcations in competitive three-dimensional Lotka–Volterra systems", *Dynamics and Stability of Systems* 8 (1993), 189–217. <https://doi.org/10.1080/02681119308806158>
- M. Gyllenberg, P. Yan and Y. Wang, "A 3D competitive Lotka–Volterra system with three limit cycles: a falsification of a conjecture by Hofbauer and So", *Applied Mathematics Letters* 19 (2006), 1–7, abstract (only classes 26–31 of Zeeman's classification may have limit cycles). <https://doi.org/10.1016/j.aml.2005.01.002>
