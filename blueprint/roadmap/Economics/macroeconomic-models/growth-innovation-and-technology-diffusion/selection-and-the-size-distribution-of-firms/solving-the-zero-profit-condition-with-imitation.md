# Solving the zero-profit condition with imitation

Let $\rho > 0$, $\gamma > 0$, $\beta \in (0, 1)$, $\theta_I \in \mathbb R$, $\eta \ge 0$, $\sigma_Z > 0$ and $\delta > 0$, and let $\lambda = \lambda_E/\lambda_F > 0$. As in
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
5. *Case $\gamma < 1$.* Suppose (32). Then there is $\mu_* < \mu^*$ with $R(\mu) > \eta$ exactly for $\mu > \mu_*$, and for every $\mu_0 \in (\mu_*, \mu^*)$ and every $\lambda \ge \Phi(\mu_0)$ some
    $\mu \in [\mu_0, \mu^*)$ satisfies $\Phi(\mu) = \lambda$ and $R(\mu) > \eta$.

*Proof.*

- *Part 1.* With $m = \mu/\sigma^2$ and $S = \sqrt{m^2 + 1/\delta^2 + 2\eta/\sigma^2} > |m|$, $d\zeta/d\mu = (-1 + m/S)/\sigma^2 < 0$. As $\mu \to -\infty$, $\zeta \ge -2m - 1/\delta \to \infty$. The value $\zeta = 1$
    is a root of the quadratic of the Lemma 2 page exactly when $\tfrac12\sigma^2 + \mu + \sigma^2/\delta + \mu/\delta - \eta = 0$, that is, $\mu = \mu^*$. Since $\mu^* < \delta\eta$, the product
    of the roots there, $2(\mu/\delta - \eta)/\sigma^2$, is negative, so the roots have opposite signs and $1$ is the positive root $\zeta(\mu^*)$; monotonicity gives the rest.

- *Limits of $\Phi$.* If $R(\mu^*) > 0$, then $\xi(\mu^*) > 0$, and as $\mu \uparrow \mu^*$ the numerator in (30) tends to $1 + \xi(\mu^*)$ while $(\zeta - 1)^2 \to 0$, so $\Phi(\mu) \to \infty$.
    As $\mu \to -\infty$ with $R$ bounded below by a positive constant, $\xi = (2R/\sigma^2)/(S' - m)$ with $S' = \sqrt{m^2 + 2R/\sigma^2}$ stays bounded when $R$ is at most linear
    in $|\mu|$; the fraction in (30) is at most of order $1/\zeta$ and $e^{-\zeta\delta} \to 0$, so $\Phi(\mu) \to 0$.

- *Monotonicity.* For $\mu_1 < \mu_2$ in the domain, $\zeta(\mu_2) < \zeta(\mu_1)$, and when $\gamma \ge 1$ also $R(\mu_2) \le R(\mu_1)$ and, by Lemma A2, $\xi(\mu_2) > \xi(\mu_1)$. By the
    monotonicity in each argument on the value-of-entry page, changing one argument at a time gives $\Phi(\mu_1) < \Phi(\mu_2)$.

- *Cases 2 and 3.* In case 2, $R = \rho > \eta$. In case 3, $R$ is decreasing in $\mu$, and (32) is $R(\mu^*) > \eta$, using $\eta - \mu^* = (\eta + (1 + \delta/2)\sigma^2)/(1 + \delta)$. So $\Phi$ is defined,
    continuous and strictly increasing on $(-\infty, \mu^*)$, with limits $0$ and $\infty$, and the intermediate value theorem gives exactly one solution.

- *Part 4.* $\mu(\lambda)$ is increasing and bounded by $\mu^*$. If its limit $\bar\mu$ were below $\mu^*$, then $\Phi(\bar\mu) \ge \lambda$ for every $\lambda$, which is impossible.
- *Case 5.* Now $R$ is increasing and affine in $\mu$, $\mu_*$ is the point where $R = \eta$, and (32) gives $R(\mu^*) > \eta$, so $\mu_* < \mu^*$. On $[\mu_0, \mu^*)$, $\Phi$ is continuous and
    $\Phi(\mu) \to \infty$ as $\mu \uparrow \mu^*$, and the intermediate value theorem applies. $\square$

The source proves the existence part of its Proposition 2 in its Appendix I by these steps, in prose, separately for $\gamma = 1$, $\gamma > 1$ and $\gamma < 1$, and
argues the large-$\lambda_E/\lambda_F$ asymptote in general; this page states the solution of the zero-profit condition, and the asymptote in cases 2 and 3.
The source then constructs the balanced growth path from this solution as for its Proposition 1; that construction, the general asymptote argument,
and the source's remark that an equilibrium exists for all large enough $\rho$ when $\gamma < 1$ are not stated here. The proofs are this page's own completion
of the source's argument.

## Depends on

- [Value of entry with imitation](value-of-entry-with-imitation.md)
- [Stationary size distribution with imitation](stationary-size-distribution-with-imitation.md)

## Proof depends on

- [Exit-barrier parameter increases with the drift](exit-barrier-parameter-increases-with-the-drift.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- E. G. J. Luttmer, "Selection, growth, and the size distribution of firms", *Quarterly Journal of Economics* 122(3):1103–1144, 2007, <https://doi.org/10.1162/qjec.122.3.1103>, Section V.B, Proposition 2 (printed p.1127), and Appendix I, Part A, conditions (29)–(32) and the existence argument, and Part B (printed pp.1139–1141).
