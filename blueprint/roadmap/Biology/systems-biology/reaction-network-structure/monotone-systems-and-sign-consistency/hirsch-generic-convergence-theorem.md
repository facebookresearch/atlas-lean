# Hirsch generic convergence theorem

This page concerns strongly monotone systems of differential equations, which may have many steady states. It asks where their bounded solutions go as time tends to infinity.

**Species graph.** For a system $\dot x = f(x)$ of $n$ species, with $x = (x_1, \dots, x_n)$ the vector of concentrations and $f_i$ the rate of change of species $i$, the species graph $G$ has one node $v_i$ per species and an edge $v_j \to v_i$ ($j \neq i$) whenever $\partial f_i / \partial x_j$ is not identically zero, labeled $+1$ if $\partial f_i/\partial x_j \ge 0$ everywhere and $-1$ if $\partial f_i/\partial x_j \le 0$ everywhere. Self-loops (diagonal Jacobian entries) are omitted for differential equations.

**Consistency.** A spin assignment is a map $\sigma : \{v_1, \dots, v_n\} \to \{+1, -1\}$, with $\sigma_i = \sigma(v_i)$. An edge $v_j \to v_i$ with label $J_{ij}$ is consistent with $\sigma$ if $J_{ij}\, \sigma_i \sigma_j = +1$. The system is monotone if some spin assignment makes every edge consistent; such an assignment is called consistent.

**Strong monotonicity.** A solution is a curve $x(t) = (x_1(t), \dots, x_n(t))$, $t \ge 0$; a second solution is written $z(t) = (z_1(t), \dots, z_n(t))$. The system is strongly monotone if, for a consistent $\sigma$, whenever $z_i(0) > x_i(0)$ for one index $i$ and $z_j(0) = x_j(0)$ for all $j \neq i$, then for all $t > 0$ and every $j$, $z_j(t) > x_j(t)$ if $\sigma_j = \sigma_i$ and $z_j(t) < x_j(t)$ if $\sigma_j \neq \sigma_i$. By [Irreducible Jacobians imply strong monotonicity](irreducible-jacobians-imply-strong-monotonicity.md), this holds for a monotone system whose Jacobian is irreducible at every state.

**Steady states and genericity.** A steady state is a state $x$ with $f(x) = 0$. A solution is bounded if its values for $t \ge 0$ stay in a bounded set. It converges to the set of steady states if its distance to that set tends to $0$ as $t \to \infty$. "Almost every" solution means every solution except those whose initial conditions form a set of measure zero.

**Theorem (Hirsch).** Let the system be strongly monotone. Then by Hirsch's generic convergence theorem almost every bounded solution converges to the set of steady states.

## Expansion

In a planar cooperative system, no periodic orbit can exist; Hirsch's theorem extends this one-dimensional-like behavior to arbitrary dimension.

## Sources

- E. D. Sontag, "Monotone and near-monotone biochemical networks", Systems and Synthetic Biology 1 (2007) 59 to 87, section "Dynamical behavior of monotone systems" (Hirsch Generic Convergence Theorem), <https://doi.org/10.1007/s11693-007-9005-9>, PMCID PMC2533521.
