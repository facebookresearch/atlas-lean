# Some basis has feasible optimal velocity

At a degenerate basic optimal solution of a linear program with time-varying bounds, several bases give the same solution, but each basis makes the solution move differently in time. This page asks whether one of these bases always moves the solution so that it stays feasible, with the best motion among all of them.

**Setting.** Consider a linear program in standard form $\max\, \tilde\gamma \cdot w$, $[\tilde A\ \ I]\, w = c$, $w \ge 0$. The program comes from flux balance analysis: free fluxes $\phi = \phi^+ - \phi^-$ are split into positive and negative parts, and $\tilde A$ is the constraint matrix acting on $(\phi^+, \phi^-)$. $s$ are the slacks (one per constraint), $I$ is the identity, $w = (\phi^+, \phi^-, s)$ and $\tilde\gamma = (\gamma, -\gamma, 0)$ is the objective, with $\gamma$ the biomass objective on the fluxes. The bound vector $c = c(t)$ depends differentiably on time, and $\dot c = dc/dt$.

**Basic solutions.** Take an index set $J = \{k_1, \dots, k_n\}$, with $n$ the number of constraints, such that $B_J$ (the corresponding columns of $[\tilde A\ \ I]$) is invertible. For a vector $a$, $w_J(a)$ has entries $(B_J^{-1} a)_j$ at position $k_j$ and $0$ off $J$. We write $w_J = w_J(c)$. An optimal solution $w = w_J(c)$ is a basic optimal solution, and every such $J$ is a basic index set of $w$. The solution is degenerate if several index sets give the same $w$. For a basic index set $J$ of $w$, the velocity of the basic solution is $\dot w = w_J(\dot c)$, and it always satisfies $[\tilde A\ \ I]\, \dot w = \dot c$.

**Optimal velocity.** Call a basic index set $J'$ of $w$ admissible when its velocity $v' = w_{J'}(\dot c)$ satisfies $v'_j \ge 0$ whenever $w_j = 0$. The velocity $\dot w$ of $J$ is optimal among all basic index sets of $w$ when $J$ is admissible and $\tilde\gamma \cdot \dot w \ge \tilde\gamma \cdot w_{J'}(\dot c)$ for every admissible basic index set $J'$ of $w$.

**Lemma.** For a basic optimal solution $w$, suppose that some vector $v$ satisfies $[\tilde A\ \ I]\, v = \dot c$ and $v_j \ge 0$ whenever $w_j = 0$, and that $\tilde\gamma \cdot v$ is bounded above over all such $v$. Then there exists a basic index set $J$ such that the velocity $\dot w = w_J(\dot c)$ satisfies $[\tilde A\ \ I]\, \dot w = \dot c$ and $\dot w_j \ge 0$ whenever $(w_J)_j = 0$, and $\dot w$ is optimal among all basic index sets of $w$.

## Expansion

The choice among degenerate bases matters. Take $\max (v_1 + v_2)$ with $v_1 \le 10$, $v_2 \le 10$, $v_1 + 2v_2 \le 30 - t$ (with $v \ge 0$ and $w = (v_1, v_2, s_1, s_2, s_3)$). The solution at $t = 0$ is $w = (10, 10, 0, 0, 0)$, with three possible bases. These yield $(10 - t, 10, t, 0, 0)$ (feasible but not optimal), $(10, 10 - t/2, 0, t/2, 0)$ (optimal until $t = 20$) and $(10, 10, 0, 0, -t)$ (infeasible). Only the second is the right one for this $c(t)$, and a different bound trajectory selects a different basis.

## Sources

- J. D. Brunner, N. Chia, "Minimizing the number of optimizations for efficient community dynamic flux balance analysis", PLoS Computational Biology 16 (2020) e1007786, Methods (Lemma 1, proof in S1 Text), <https://doi.org/10.1371/journal.pcbi.1007786> (PMC7546477).
