# When a basic optimal solution is degenerate

A basic optimal solution of a linear program in standard form, such as the flux-balance program of an organism in community dynamic FBA, can come from more than one basic index set. This page asks when that happens, in terms of the values of the basic variables and the columns of the constraint matrix.

**Basic solutions.** Write the program in standard form $\max\, \tilde\gamma \cdot w$, $[\tilde A\ \ I]\, w = c$, $w \ge 0$. Free fluxes are split into positive and negative parts $\phi^+, \phi^-$, and $\tilde A$ is the constraint matrix acting on them. $s$ are the slacks (one per constraint), $I$ is the identity, $w = (\phi^+, \phi^-, s)$, $\tilde\gamma$ is the objective and $c$ is the bound vector. Take an index set $J = \{k_1, \dots, k_n\}$, with $n$ the number of constraints, such that $B_J$ (the corresponding columns of $[\tilde A\ \ I]$) is invertible. Then $w_J(c)$ has entries $(B_J^{-1} c)_j$ at position $k_j$ and $0$ off $J$. An optimal solution $w = w_J(c)$ is a basic optimal solution, with basic index set $J$ and basic variables $w_k$ for $k \in J$. It is degenerate if several index sets give the same $w$. $B_{J \setminus \{k\}}$ is the matrix of the columns of $[\tilde A\ \ I]$ with index in $J$ other than $k$.

**Proposition.** Let $w = w_J(c)$ be a basic optimal solution, and consider when it is degenerate. A basic variable $w_k = 0$ ($k \in J$) is necessary for this, and sufficient when some column of $[\tilde A\ \ I]$ with index outside $J$ is not in the column space of $B_{J \setminus \{k\}}$ (exchange it for $k$). A zero basic variable alone is not enough. For $\max \phi$ subject to $\phi \le 1$, $0 \cdot \phi \le 0$, the optimum $w = (1, 0, 0, 0)$ (entries ordered $(\phi^+, \phi^-, s_1, s_2)$) has the unique basis $\{\phi^+, s_2\}$ although $s_2 = 0$.

## Sources

- J. D. Brunner, N. Chia, "Minimizing the number of optimizations for efficient community dynamic flux balance analysis", PLoS Computational Biology 16 (2020) e1007786, Methods (paragraph after Definition 1), <https://doi.org/10.1371/journal.pcbi.1007786> (PMC7546477).
