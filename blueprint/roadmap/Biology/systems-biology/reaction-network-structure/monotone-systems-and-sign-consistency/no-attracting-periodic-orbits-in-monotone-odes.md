# No attracting periodic orbits in monotone ODEs

This page concerns the long-time behavior of continuous-time monotone systems of differential equations. It asks whether such a system can have a stable oscillation, that is, an attracting periodic orbit.

**Species graph.** For a system $\dot x = f(x)$ of $n$ species, with $x = (x_1, \dots, x_n)$ the vector of concentrations and $f_i$ the rate of change of species $i$, the species graph $G$ has one node $v_i$ per species and an edge $v_j \to v_i$ ($j \neq i$) whenever $\partial f_i / \partial x_j$ is not identically zero, labeled $+1$ if $\partial f_i/\partial x_j \ge 0$ everywhere and $-1$ if $\partial f_i/\partial x_j \le 0$ everywhere. Self-loops (diagonal Jacobian entries) are omitted for differential equations; a sign-changing entry is split into an activating and an inhibiting path through an added intermediate node, so $G$ has no multiple edges.

**Monotone systems.** A spin assignment is a map $\sigma : \{v_1, \dots, v_n\} \to \{+1, -1\}$, with $\sigma_i = \sigma(v_i)$. An edge $v_j \to v_i$ with label $J_{ij}$ is consistent with $\sigma$ if $J_{ij}\, \sigma_i \sigma_j = +1$: positive edges join equal spins and negative edges join opposite spins. The system is called monotone (with respect to an orthant order) if some spin assignment makes every edge consistent. It is continuous-time when it is given by the differential equation $\dot x = f(x)$, not by a difference equation.

**Periodic orbits.** A periodic orbit is the set of states visited by a non-constant solution $x(t)$ with $x(t + T) = x(t)$ for some period $T > 0$ and all $t$. It is attracting if every solution that starts close enough to it converges to it as $t \to \infty$.

**Theorem.** Continuous-time monotone systems admit no attracting periodic orbits.

## Expansion

In a planar cooperative system, a periodic orbit would require $\dot x$ to have opposite signs at two points with the same $x$ and ordered $y$, contradicting monotonicity. Monotonicity allows positive feedback and negative self-loops (degradation) but forbids negative loops between distinct species.

## Sources

- E. D. Sontag, "Monotone and near-monotone biochemical networks", Systems and Synthetic Biology 1 (2007) 59 to 87, section "Dynamical behavior of monotone systems" (no stable oscillations, and the planar argument), <https://doi.org/10.1007/s11693-007-9005-9>, PMCID PMC2533521.
