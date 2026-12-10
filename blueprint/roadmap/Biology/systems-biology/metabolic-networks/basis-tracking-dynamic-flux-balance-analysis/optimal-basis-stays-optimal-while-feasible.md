# Optimal basis stays optimal while feasible

In community dynamic flux balance analysis, each organism's fluxes solve a linear program whose bounds change with time. This page asks how long an optimal basis found at one time keeps giving the optimal fluxes, so that the dynamics can be integrated without solving the program again.

**Community dynamic FBA.** Organisms $i = 1, \dots, p$ with biomass $x_i$ share nutrients $y$. At each time $t$, organism $i$ chooses internal fluxes $\phi_i \in \mathbb{R}^{d}$ ($d$ the number of internal fluxes) solving a linear program

$$\max\ \gamma_i \cdot \phi_i \quad \text{s.t.}\quad A_i \phi_i \le c_i(t),\ \ \Gamma_i^\dagger \phi_i = 0,$$

where $\gamma_i$ is the biomass objective and $\Gamma_i^\dagger$ the internal stoichiometry (steady state). $\Gamma_i^\ast$ is the exchange stoichiometry, so $\Gamma_i^\ast \phi_i$ are the exchange fluxes. $A_i$ stacks the blocks $\Gamma_i^\ast$, $-\Gamma_i^\ast$, $I$, $-I$, so $A_i \phi_i \le c_i(t)$ gives upper and lower bounds on the exchange and internal fluxes. The bounds $c_i(t)$ depend on the current nutrient concentrations (uptake limits). Then

$$\frac{dx_i}{dt} = x_i\, \gamma_i \cdot \phi_i(t), \qquad \frac{dy}{dt} = -\sum_i x_i\, \Gamma_i^\ast \phi_i(t).$$

**Basic solutions.** For one organism (index $i$ dropped, $c = c_i(t)$), write the program in standard form $\max\, \tilde\gamma \cdot w$, $[\tilde A\ \ I]\, w = c$, $w \ge 0$. Free fluxes are split into positive and negative parts, $\phi = \phi^+ - \phi^-$. $\tilde A = [A\ \ -A]$ is the constraint matrix acting on $(\phi^+, \phi^-)$, $s$ are the slacks (one per constraint), $I$ is the identity, $w = (\phi^+, \phi^-, s)$ and $\tilde\gamma = (\gamma, -\gamma, 0)$. Take an index set $J = \{k_1, \dots, k_n\}$, with $n$ the number of constraints, such that $B_J$ (the corresponding columns of $[\tilde A\ \ I]$) is invertible. Then $w_J(c)$ has entries $(B_J^{-1} c)_j$ at position $k_j$ and $0$ off $J$. The $w_k$ with $k \in J$ are the basic variables of $J$.

**Optimal basis.** Let $N$ be the matrix of the columns of $[\tilde A\ \ I]$ with index outside $J$, and let $\tilde\gamma_J$, $\tilde\gamma_N$ be the row vectors of the entries of $\tilde\gamma$ with index in and outside $J$. The reduced costs of $J$ are the entries of $\tilde\gamma_N - \tilde\gamma_J B_J^{-1} N$. An optimal basis at time $t_0$ is an index set $J$ with $B_J$ invertible, $w_J(c(t_0)) \ge 0$ and all reduced costs $\le 0$. Then $w_J(c(t_0))$ is an optimal solution. At a degenerate optimum, a basic index set $J$ with $w = w_J(c(t_0))$ need not be an optimal basis in this sense, because its reduced costs can have the wrong sign.

**Proposition.** Fix an optimal basis $J$ at time $t_0$. As long as $w_J(c(t)) \ge 0$, the vector $w_J(c(t))$ is still optimal (the reduced costs do not depend on $c$), so the fluxes $\phi_i(t)$ are an explicit linear function of $c_i(t)$ and the ODEs above can be integrated with no further optimization. The linear program must be re-solved only when some basic variable reaches $0$.

## Expansion

Optimality of a basis is certified by the sign of the reduced costs $\tilde\gamma_N - \tilde\gamma_J B_J^{-1} N$, which involve only the constraint matrix and objective, not $c$. Feasibility $B_J^{-1} c \ge 0$ is the only condition that changes with time, so the basis stays optimal until a basic variable crosses zero. On a four-species community, this reduces the number of linear programs solved by at least $91\%$ relative to re-optimizing at each step.

## Sources

- J. D. Brunner, N. Chia, "Minimizing the number of optimizations for efficient community dynamic flux balance analysis", PLoS Computational Biology 16 (2020) e1007786, Methods (forward simulation with a basic index set, text leading to Equations (14)–(15)), <https://doi.org/10.1371/journal.pcbi.1007786> (PMC7546477).
