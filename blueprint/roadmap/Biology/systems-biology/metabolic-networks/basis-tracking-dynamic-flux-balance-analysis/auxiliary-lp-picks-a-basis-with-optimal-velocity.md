# Auxiliary LP picks a basis with optimal velocity

When the basic optimal solution of an organism's flux-balance program in community dynamic FBA is degenerate, forward simulation needs a basis whose motion stays feasible and optimal. This page describes how to get such a basis from a second linear program that is built on the active constraints.

**Setting.** At time $t$, organism $i$ chooses internal fluxes $\phi_i \in \mathbb{R}^{d}$ ($d$ the number of internal fluxes) solving

$$\max\ \gamma_i \cdot \phi_i \quad \text{s.t.}\quad A_i \phi_i \le c_i(t),\ \ \Gamma_i^\dagger \phi_i = 0,$$

where $\gamma_i$ is the biomass objective and $\Gamma_i^\dagger$ the internal stoichiometry (steady state). $A_i$ stacks the blocks $\Gamma_i^\ast$, $-\Gamma_i^\ast$, $I$, $-I$, with $\Gamma_i^\ast$ the exchange stoichiometry, so $A_i \phi_i \le c_i(t)$ bounds the exchange and internal fluxes. The bounds $c_i(t)$ depend on the nutrient concentrations, and $\dot c = dc_i/dt$.

**Basic solutions.** Write the program in standard form $\max\, \tilde\gamma \cdot w$, $[\tilde A\ \ I]\, w = c$, $w \ge 0$. Free fluxes are split into positive and negative parts $\phi^+, \phi^-$, and $\tilde A$ is the constraint matrix acting on them. $s$ are the slacks (one per constraint), $I$ is the identity, $w = (\phi^+, \phi^-, s)$ and $c = c_i(t)$. Take an index set $J = \{k_1, \dots, k_n\}$, with $n$ the number of constraints, such that $B_J$ (the corresponding columns of $[\tilde A\ \ I]$) is invertible. For a vector $a$, $w_J(a)$ has entries $(B_J^{-1} a)_j$ at position $k_j$ and $0$ off $J$, and $w_J = w_J(c)$. An optimal $w = w_J(c)$ is a basic optimal solution, and every such $J$ is a basic index set of $w$. A slack is basic when its index is in $J$.

**Active constraints.** The constraints are the rows $a_j$ of $A_i$ or of $\Gamma_i^\dagger$, with bound $c_{ij}(t)$ (the $j$-th entry of $c_i(t)$, taken as $0$ for the rows of $\Gamma_i^\dagger$). A constraint is active at $\phi_i$ when $a_j \cdot \phi_i = c_{ij}(t)$. The variable $\dot\phi_i$ is the rate of change of the internal fluxes.

**Proposition.** Let $w$ be a basic optimal solution with flux part $\phi_i$. Look for a basic index set $J$ of $w$ whose velocity $\dot w = w_J(\dot c)$ satisfies $[\tilde A\ \ I]\, \dot w = \dot c$ and $\dot w_j \ge 0$ whenever $(w_J)_j = 0$, and is optimal among all basic index sets of $w$. Such a $J$ is found by solving the auxiliary linear program

$$\max\ \gamma_i \cdot \dot\phi_i \quad \text{s.t.} \quad a_j \cdot \dot\phi_i \le \frac{d c_{ij}}{dt} \ \text{ for all constraints } a_j \text{ active at } \phi_i,$$

and keeping the $d$ active constraints whose slacks are non-basic in its solution.

## Expansion

The auxiliary program on the active constraints picks the basis whose motion stays feasible and optimal for the given $\dot c$.

## Sources

- J. D. Brunner, N. Chia, "Minimizing the number of optimizations for efficient community dynamic flux balance analysis", PLoS Computational Biology 16 (2020) e1007786, Methods (Equation (19) and Algorithm 1), <https://doi.org/10.1371/journal.pcbi.1007786> (PMC7546477).
