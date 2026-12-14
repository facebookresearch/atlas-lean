# The closed-loop DBMF dynamics under game-theoretic activation

For parameters `P` and
$x : \iota \to \mathbb{R}$, read as the infected fractions $x_d$ of the classes, with prevalence
$\bar x = \sum_t m_t x_t$, the next state has entries
$(1 - \delta) x_d + (1 - x_d) \beta \deg_d \bar x$ if $\bar x \le 1 / (L \beta \deg_d)$ and
$(1 - \delta) x_d$ otherwise, with $x / 0$ read as $0$: the susceptible nodes of class $d$ activate
exactly when the prevalence is at most $1 / (L \beta \deg_d)$, and infected nodes never activate.
The map is defined on all of $\mathbb{R}^\iota$.

## Sources

- introduced here, for the closed-loop dynamics (4.9) of A. R. Hota, T. Sneh and K. Gupta, "Impacts of game-theoretic activation on epidemic spread over dynamical networks", SIAM Journal on Control and Optimization 60 (2022), S92–S118, numbering of arXiv:2011.00445v2 (the version read), §4.3.2, which is stated there for the infected proportions $x_d(k)$ of the nodes of each degree $d \in D$, $\beta, \delta \in [0, 1]$ and $L \in \mathbb{R}_+$, as the dynamics the source adopts in place of the limit (4.8) of its quantal response dynamics (4.6) as $\lambda \to \infty$, with an activation cost $c > 1$ of the infected nodes; that limit activates with probability $1/2$ when $\bar x(k) = 1 / (L \beta d)$.
