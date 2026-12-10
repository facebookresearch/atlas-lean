# Kamke's theorem for monotone systems

This page concerns how a monotone system of differential equations responds when the initial concentration of one species is raised. It compares the perturbed solution with the unperturbed one, species by species, for all later times.

**Species graph.** For a system $\dot x = f(x)$ of $n$ species, the species graph $G$ has one node $v_i$ per species and an edge $v_j \to v_i$ ($j \neq i$) whenever $\partial f_i / \partial x_j$ is not identically zero, labeled $+1$ if $\partial f_i/\partial x_j \ge 0$ everywhere and $-1$ if $\partial f_i/\partial x_j \le 0$ everywhere. Here $x = (x_1, \dots, x_n)$ is the vector of species concentrations and $f_i$ is the rate of change of species $i$. Self-loops (diagonal Jacobian entries) are omitted for differential equations; a sign-changing entry is split into an activating and an inhibiting path through an added intermediate node, so $G$ has no multiple edges.

**Consistency.** A spin assignment is a map $\sigma : \{v_1, \dots, v_n\} \to \{+1, -1\}$; $\sigma_j = \sigma(v_j)$ is the spin of node $v_j$. An edge $v_j \to v_i$ with label $J_{ij}$ is consistent with $\sigma$ if $J_{ij}\, \sigma_i \sigma_j = +1$: positive edges join equal spins and negative edges join opposite spins. The assignment $\sigma$ is consistent if every edge of $G$ is consistent with it.

**Solutions.** A solution of $\dot x = f(x)$ is a curve $x(t) = (x_1(t), \dots, x_n(t))$ for times $t \ge 0$, whose coordinate $x_j(t)$ is the concentration of species $j$ at time $t$. A second solution is written $z(t) = (z_1(t), \dots, z_n(t))$, where $z_j(t)$ is its $j$-th coordinate at time $t$; in particular $z_i(0)$ and $z_j(0)$ are the initial concentrations of species $i$ and $j$ along $z$, and $x_i(0)$, $x_j(0)$ those along $x$.

**Theorem (Kamke's theorem).** Let $\sigma$ be consistent, let $x(t)$ be a solution, and let $z(t)$ be the solution from the initial state obtained by increasing only coordinate $i$, with $\sigma_i = +1$: $z_i(0) > x_i(0)$ and $z_j(0) = x_j(0)$ for $j \neq i$. Then for all $t \ge 0$, $z_j(t) \ge x_j(t)$ for every $j$ with $\sigma_j = +1$ and $z_j(t) \le x_j(t)$ for every $j$ with $\sigma_j = -1$, with at least one inequality strict.

## Expansion

Kamke's theorem formalizes predictable responses: an up-perturbation of one species propagates as an unambiguous rise or fall of every other species, whatever the kinetic constants or rate laws, because every path between two nodes has the same sign.

## Sources

- E. D. Sontag, "Monotone and near-monotone biochemical networks", Systems and Synthetic Biology 1 (2007) 59 to 87, section "Consistent response to perturbations" (Kamke's theorem), <https://doi.org/10.1007/s11693-007-9005-9>, PMCID PMC2533521.
