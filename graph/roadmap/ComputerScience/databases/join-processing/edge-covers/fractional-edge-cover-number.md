# Fractional edge cover number of a join

The fractional edge cover number $\rho^*$ of a finite named join hypergraph is the minimum of $\sum_{R\in\sigma}x_R$, where $\sigma$ is its set of relation names, over all its [fractional edge covers](is-fractional-edge-cover.md) $(x_R)_{R\in\sigma}$, which give each relation name $R$ a nonnegative real weight $x_R$. The sum runs over relations, not over attributes or distinct headings. A feasible assignment [attains this minimum](is-least-fractional-edge-cover-number.md).

## Sources

- A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42(4) (2013), 1737–1767, §3.1, p. 1742 ($\rho^*(Q)$, the cost of an optimal solution of LP (3.1)).
