# Irreducible Jacobians imply strong monotonicity

This page concerns monotone systems of differential equations. It asks which condition on the Jacobian matrices makes a perturbation of one species change every other species strictly, and not only weakly, at all later times.

**Species graph.** For a system $\dot x = f(x)$ of $n$ species, with $x = (x_1, \dots, x_n)$ the vector of concentrations and $f_i$ the rate of change of species $i$, the species graph $G$ has one node $v_i$ per species and an edge $v_j \to v_i$ ($j \neq i$) whenever $\partial f_i / \partial x_j$ is not identically zero, labeled $+1$ if $\partial f_i/\partial x_j \ge 0$ everywhere and $-1$ if $\partial f_i/\partial x_j \le 0$ everywhere. Self-loops (diagonal Jacobian entries) are omitted for differential equations. A directed graph is strongly connected if every node can be reached from every other node by a path that follows the edge directions.

**Monotone systems.** A spin assignment is a map $\sigma : \{v_1, \dots, v_n\} \to \{+1, -1\}$, with $\sigma_i = \sigma(v_i)$. An edge $v_j \to v_i$ with label $J_{ij}$ is consistent with $\sigma$ if $J_{ij}\, \sigma_i \sigma_j = +1$: positive edges join equal spins and negative edges join opposite spins. The system is called monotone (with respect to an orthant order) if some spin assignment makes every edge consistent; such an assignment is called consistent.

**Jacobian and irreducibility.** The Jacobian at a state $x$ is the $n \times n$ matrix with entries $\partial f_i/\partial x_j(x)$. It is irreducible if the directed graph with one node per species and an edge $v_j \to v_i$ ($j \neq i$) for each entry $\partial f_i/\partial x_j(x)$ that is nonzero is strongly connected. An entry is non-identically-zero if it is nonzero at some state.

**Strong monotonicity.** A solution is a curve $x(t) = (x_1(t), \dots, x_n(t))$, $t \ge 0$; a second solution is written $z(t) = (z_1(t), \dots, z_n(t))$. The system is strongly monotone if, for a consistent $\sigma$, whenever $z_i(0) > x_i(0)$ for one index $i$ and $z_j(0) = x_j(0)$ for all $j \neq i$, then for all $t > 0$ and every $j$, $z_j(t) > x_j(t)$ if $\sigma_j = \sigma_i$ and $z_j(t) < x_j(t)$ if $\sigma_j \neq \sigma_i$. This is stronger than the weak inequalities of Kamke's theorem.

**Theorem.** Let the system be monotone. If the Jacobian is irreducible at every state (the graph is strongly connected and every non-identically-zero entry is nonzero everywhere), the system is strongly monotone.

## Sources

- E. D. Sontag, "Monotone and near-monotone biochemical networks", Systems and Synthetic Biology 1 (2007) 59 to 87, section "Dynamical behavior of monotone systems" (sufficient condition for strong monotonicity), <https://doi.org/10.1007/s11693-007-9005-9>, PMCID PMC2533521.
