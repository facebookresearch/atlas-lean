# Smith-Waltman competitive exclusion in the variable-yield (Droop) chemostat

In the variable-yield (cell quota) chemostat, the competitive exclusion principle holds: the species with the smallest break-even external nutrient concentration excludes all others.

For $n$ species with internal nutrient quotas $Q_i$ and densities $x_i$ let $S' = D(S^0 - S) - \sum_i \rho_i(S, Q_i)x_i$, $Q_i' = \rho_i(S, Q_i) - \mu_i(Q_i)Q_i$, $x_i' = (\mu_i(Q_i) - D)x_i$, with $D, S^0 > 0$, uptake $\rho_i$ increasing in $S$ and nonincreasing in $Q_i$ with $\rho_i(0, Q) = 0$, and growth $\mu_i(Q) = \mu_{i\infty}(1 - Q_{\min, i}/Q)^+$ (Droop) or similar increasing growth. Let $Q_i^*$ solve $\mu_i(Q_i^*) = D$ and the break-even concentration $S_i^*$ solve $\rho_i(S_i^*, Q_i^*) = DQ_i^*$.

**Theorem (Smith and Waltman, 1994).** If $S_1^* < S_2^* \le \dots \le S_n^*$ and $S_1^* < S^0$, then every solution with $x_1(0) > 0$ converges to the equilibrium at which only species 1 survives:

$$
\lim_{t \to \infty}(S, Q_1, x_1) = (S_1^*, Q_1^*, x_1^*), \qquad \lim_{t \to \infty}x_j(t) = 0 \ (j \ge 2).
$$

This extends the constant-yield competitive exclusion principle to models with internal nutrient storage.

## Depends on

None.

## Proof depends on

- [Droop cell-quota model of variable-yield microbial growth](../../../Biology/microbiology/microbial-growth/droop-cell-quota-growth-model.md)
- [Competitive exclusion in the chemostat](../../../Biology/population-dynamics/chemostat/competitive-exclusion-in-the-chemostat.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The variable-yield (cell quota) chemostat model and conservation of total nutrient.
2. Break-even quota and break-even external concentration of each species.
3. Global convergence to the single-survivor equilibrium via reduction and monotonicity.

## Sources

- [H. L. Smith and P. Waltman, *Competition for a single limiting resource in continuous culture: the variable-yield model*, SIAM J. Appl. Math. 54 (1994), 1113-1131](https://doi.org/10.1137/s0036139993245344)
