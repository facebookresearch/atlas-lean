# Ellermeyer competitive exclusion in the chemostat with delayed growth response

When nutrient uptake contributes to growth only after a delay, competitive exclusion in the chemostat persists: the species with the lowest delay-adjusted break-even concentration wins.

For two species let $S'(t) = D(S^0 - S(t)) - \sum_{i=1}^2 x_i(t)p_i(S(t))$, $x_i'(t) = -Dx_i(t) + e^{-D\tau_i}p_i(S(t - \tau_i))x_i(t - \tau_i)$, with delays $\tau_i \ge 0$, $D, S^0 > 0$ and $p_i \in C^1$ increasing with $p_i(0) = 0$ (unit yields), with nonnegative continuous initial histories. Define delay-adjusted break-even concentrations $\lambda_i$ by $e^{-D\tau_i}p_i(\lambda_i) = D$.

**Theorem (Ellermeyer, 1994).** If $\lambda_1 < \lambda_2$ and $\lambda_1 < S^0$, then every solution with $x_1 > 0$ on the initial interval satisfies

$$
\lim_{t \to \infty}S(t) = \lambda_1, \qquad \lim_{t \to \infty}x_2(t) = 0, \qquad \lim_{t \to \infty}x_1(t) = x_1^* > 0.
$$

The factor $e^{-D\tau_i}$ accounts for washout of biomass during the delay, so delays penalize a species but do not permit coexistence.

## Depends on

None.

## Proof depends on

- [Competitive exclusion in the chemostat](../../../Biology/population-dynamics/chemostat/competitive-exclusion-in-the-chemostat.md)
- [Gronwall inequality](../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Delay chemostat model with delayed growth response and loss during the delay.
2. Delay-adjusted break-even concentrations and a priori bounds on solutions.
3. Global exclusion by Lyapunov functional and fluctuation arguments for delay equations.

## Sources

- [S. F. Ellermeyer, *Competition in the chemostat: global asymptotic behavior of a model with delayed response in growth*, SIAM J. Appl. Math. 54 (1994), 456-465](https://doi.org/10.1137/s003613999222522x)
