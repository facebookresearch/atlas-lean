# Solving the zero-profit condition with imitation

Let $\rho > 0$, $\gamma > 0$, $\beta \in (0, 1)$, $\theta_I \ge 0$, $\eta \ge 0$, $\sigma_Z > 0$ and $\delta > 0$, and let $\lambda = \lambda_E/\lambda_F > 0$. As in
[exit-barrier parameter increases with the drift](exit-barrier-parameter-increases-with-the-drift.md), put $c = (1 - \beta)/\beta$, $\sigma = \sigma_Z/c$, $R(\mu) = \rho + (\gamma - 1)[\theta_I + c(\eta - \mu)]$ for the gap
$r - \kappa$, and $\xi(\mu)$ where $R(\mu) > 0$. Let $\zeta(\mu)$ be the tail index of the [stationary size distribution with imitation](stationary-size-distribution-with-imitation.md), and

$$\mu^* = \frac{\delta\eta - (1 + \delta/2)\sigma^2}{1 + \delta} .$$

On the set of drifts $\mu < \mu^*$ with $R(\mu) > 0$, let $\Phi(\mu)$ be the right-hand side of the source's equation (30), as in the [value of entry with imitation](value-of-entry-with-imitation.md), at
$(\xi, \zeta, r - \kappa) = (\xi(\mu), \zeta(\mu), R(\mu))$. The zero-profit condition is $\Phi(\mu) = \lambda$, and the condition $r > \kappa + \eta$ is $R(\mu) > \eta$.

1. *Tail index.* $\zeta$ is continuous and strictly decreasing, $\zeta(\mu) > 1$ if and only if $\mu < \mu^*$, $\zeta(\mu) \to 1$ as $\mu \uparrow \mu^*$, and $\zeta(\mu) \to \infty$ as $\mu \to -\infty$.
2. *Case $\gamma = 1$, $\rho > \eta$.* For every $\lambda > 0$ exactly one $\mu < \mu^*$ satisfies $\Phi(\mu) = \lambda$, and there $R = \rho > \eta$.
3. *Case $\gamma > 1$.* Suppose the source's conditions (31), as in Lemma A2, and (32),

    $$\rho > \eta + (1 - \gamma)\Bigl(\theta_I + \frac{1 - \beta}{\beta}\cdot\frac{\eta + (1 + \delta/2)\sigma^2}{1 + \delta}\Bigr) .$$

    Then $R(\mu) > \eta$ for all $\mu < \mu^*$, and for every $\lambda > 0$ exactly one $\mu < \mu^*$ satisfies $\Phi(\mu) = \lambda$.

4. *Zipf limit.* In cases 2 and 3, the solution $\mu(\lambda)$ increases to $\mu^*$ as $\lambda \to \infty$, so $\zeta(\mu(\lambda)) \to 1$.
5. *Case $\gamma < 1$.* Suppose (32). Then there is $\mu_* < \mu^*$ with $R(\mu) > \eta$ exactly for $\mu > \mu_*$, and for all large enough $\lambda$ some $\mu \in (\mu_*, \mu^*)$ satisfies $\Phi(\mu) = \lambda$.

The source proves the existence part of its Proposition 2 in its Appendix I, in prose, separately for $\gamma = 1$, $\gamma > 1$ and $\gamma < 1$, and argues the large-$\lambda_E/\lambda_F$ asymptote in general; this page states the solution of the zero-profit condition, and the asymptote in cases 2 and 3. The source then constructs the balanced growth path from this solution as for its Proposition 1; that construction, the general asymptote argument, and the source's remark that an equilibrium exists for all large enough $\rho$ when $\gamma < 1$ are not stated here.

## Depends on

- [Value of entry with imitation](value-of-entry-with-imitation.md)
- [Stationary size distribution with imitation](stationary-size-distribution-with-imitation.md)

## Proof depends on

- [Exit-barrier parameter increases with the drift](exit-barrier-parameter-increases-with-the-drift.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- E. G. J. Luttmer, "Selection, growth, and the size distribution of firms", *Quarterly Journal of Economics* 122(3):1103–1144, 2007, <https://doi.org/10.1162/qjec.122.3.1103>, Section V.B, Proposition 2 (printed p.1127), and Appendix I, Part A, conditions (29)–(32) and the existence argument, and Part B (printed pp.1139–1141).
