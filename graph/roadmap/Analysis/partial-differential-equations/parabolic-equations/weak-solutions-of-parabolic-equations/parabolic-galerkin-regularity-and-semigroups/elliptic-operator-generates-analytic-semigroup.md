# Analytic semigroup generation by smooth uniformly elliptic Dirichlet operators

The $L^2$ realization of a smooth uniformly elliptic second-order Dirichlet operator on a smooth bounded domain is sectorial and generates an analytic $C_0$-semigroup on $L^2(U)$, providing instantaneous temporal smoothing for homogeneous parabolic evolution.

Let $U \subseteq \mathbb{R}^n$ be a smooth bounded domain and let $L u = -\sum_{i,j} \partial_i(a^{ij} \partial_j u) + \sum_i b^i \partial_i u + c u$ be uniformly elliptic with symmetric $a^{ij} = a^{ji} \in C^\infty(\overline{U})$ and $b^i, c \in C^\infty(\overline{U})$ (acting on complex-valued $L^2(U; \mathbb{C})$). Define the unbounded operator $A : D(A) \subseteq L^2(U) \to L^2(U)$ by $Au = -Lu$ on $D(A) = H^2(U) \cap H^1_0(U)$. Then there exist constants $\omega \in \mathbb{R}$, $\delta \in (0, \pi/2)$, and $M > 0$ such that:

1. the sector $\Sigma_{\omega, \delta} = \{\lambda \in \mathbb{C} : \lambda \ne \omega,\; |\arg(\lambda - \omega)| < \frac{\pi}{2} + \delta\}$ lies in the resolvent set $\rho(A)$, with

$$
\|(\lambda I - A)^{-1}\|_{\mathcal{L}(L^2(U))} \le \frac{M}{|\lambda - \omega|} \qquad \text{for all } \lambda \in \Sigma_{\omega, \delta};
$$

2. $A$ is densely defined and closed, and generates an analytic $C_0$-semigroup $\{S(t)\}_{t \ge 0}$ on $L^2(U)$ such that $S(t) g \in D(A^k)$ for every $g \in L^2(U)$, $t > 0$, and $k \ge 1$, and $u(t) = S(t) g$ solves $u'(t) + Lu(t) = 0$ for $t > 0$ with $u(0) = g$.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md)
- [Sobolev space $H^1_0(U)$](../../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Smooth bounded domain](../is-smooth-bounded-domain.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../../operator-theory/strongly-continuous-contraction-semigroups.md)
- [Closedness of a partial linear map](../../../../operator-theory/spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Solution of a coercive variational problem](../../../../numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/variational-solution.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../../operator-theory/strongly-continuous-contraction-semigroups.md)
- [A continuous map into a Hausdorff space has a closed graph](../../../../../Topology/general-topology/hausdorff-separation/closed-graph-of-a-continuous-map.md)
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md)

## Expansion

- Density of the Dirichlet domain in $L^2(U;\mathbb C)$
- Gårding's inequality and the numerical range of the shifted sesquilinear form
- Complex Lax–Milgram solvability and the sectorial resolvent estimate
- Global $H^2$ boundary regularity for the Dirichlet problem
- Closedness of the Dirichlet operator from a bounded resolvent
- Dunford–Taylor construction of the analytic semigroup and strong continuity at zero
- Positive-time regularity in the domains of all generator powers and the evolution equation

## Sources

- [A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Springer, 1983](https://doi.org/10.1007/978-1-4612-5561-1), Chapter 7, Section 7.2, Theorem 7.2.7, pp. 211–215.
