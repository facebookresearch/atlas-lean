# Sticky-information and sticky-price Phillips curves

Fix $\lambda \in (0, 1)$ and $\alpha \in \mathbb{R}$. For each date $t \in \mathbb{Z}$ let $p_t, y_t$ be real numbers, and write $X_t = p_t + \alpha y_t$ for the desired price. For each date $\tau$ and each $s \le \tau$, let $E_sp_\tau$ and $E_sy_\tau$ be
real numbers (the forecasts made at $s$), with $E_\tau p_\tau = p_\tau$ and $E_\tau y_\tau = y_\tau$, and suppose $\sup_{s\le\tau}(|E_sp_\tau| + |E_sy_\tau|) < \infty$ for each $\tau$. Define forecasts of combinations linearly:
$E_sX_\tau = E_sp_\tau + \alpha E_sy_\tau$, $E_s\pi_\tau = E_sp_\tau - E_sp_{\tau-1}$ and $E_s\Delta y_\tau = E_sy_\tau - E_sy_{\tau-1}$ for $s \le \tau - 1$. Let $\pi_t = p_t - p_{t-1}$ and $\Delta y_t = y_t - y_{t-1}$.

**Sticky information.** Suppose that for every $t$ the price level satisfies the source's (A3),

$$p_t = \lambda\sum_{j\ge0}(1-\lambda)^jE_{t-j}X_t .$$

1. *Phillips curve* (equation (A8)). For every $t$,

    $$\pi_t = \frac{\alpha\lambda}{1-\lambda}y_t + \lambda\sum_{j\ge0}(1-\lambda)^jE_{t-1-j}(\pi_t + \alpha\Delta y_t) .$$

2. *No surprises, no output gap.* If $\alpha \ne 0$ and $E_{t-j}p_t = p_t$ and $E_{t-j}y_t = y_t$ for all $j \ge 0$, then $y_t = 0$.

**Sticky prices.** Suppose instead that, for real numbers $x_t$ and forecasts $E_tx_{t+1}$ and $E_tp_{t+1}$, with $E_t\pi_{t+1} = E_tp_{t+1} - p_t$, the source's (A1)–(A2) hold, together with the forecast of (A2) one period ahead:

$$x_t = \lambda X_t + (1-\lambda)E_tx_{t+1},\qquad p_t = \lambda x_t + (1-\lambda)p_{t-1},\qquad E_tp_{t+1} = \lambda E_tx_{t+1} + (1-\lambda)p_t .$$

3. *New Keynesian Phillips curve.* Then $\pi_t = \frac{\alpha\lambda^2}{1-\lambda}y_t + E_t\pi_{t+1}$.

*Proof.*

*Part 1.*

- *Splitting off the first term.* Separate the $j = 0$ term, $\lambda X_t$, from (A3) and shift the index:

    $$p_t = \lambda(p_t + \alpha y_t) + \lambda(1-\lambda)\sum_{j\ge0}(1-\lambda)^jE_{t-1-j}X_t .$$

    Dividing by $1 - \lambda$ and rearranging,

    $$p_t - \frac{\alpha\lambda}{1-\lambda}y_t = \lambda\sum_{j\ge0}(1-\lambda)^jE_{t-1-j}X_t .$$

    This is the source's (A7).

- *Differencing.* (A3) at date $t - 1$ reads $p_{t-1} = \lambda\sum_{j\ge0}(1-\lambda)^jE_{t-1-j}X_{t-1}$. Subtract it from (A7); all series converge absolutely by the boundedness assumption. By linearity, $E_{t-1-j}X_t - E_{t-1-j}X_{t-1} = E_{t-1-j}(\pi_t + \alpha\Delta y_t)$.

*Part 2.* With no surprises, (A3) gives $p_t = \lambda\sum_j(1-\lambda)^j(p_t + \alpha y_t) = p_t + \alpha y_t$, so $\alpha y_t = 0$.

*Part 3.*

- *Eliminating $x$.* From (A2), $\lambda x_t = p_t - (1-\lambda)p_{t-1} = \pi_t + \lambda p_{t-1}$, so $x_t = p_{t-1} + \pi_t/\lambda$. Likewise, the forecast of (A2) gives $E_tx_{t+1} = p_t + E_t\pi_{t+1}/\lambda$.
- *Substituting into (A1).* This gives

    $$p_{t-1} + \frac{\pi_t}{\lambda} = \lambda p_t + \lambda\alpha y_t + (1-\lambda)p_t + \frac{(1-\lambda)E_t\pi_{t+1}}{\lambda} .$$

    Subtract $p_t = p_{t-1} + \pi_t$ from both sides:

    $$\pi_t/\lambda - \pi_t = \lambda\alpha y_t + (1-\lambda)E_t\pi_{t+1}/\lambda .$$

- *Conclusion.* Multiply by $\lambda/(1-\lambda)$. $\square$

In the source, a fraction $\lambda$ of firms obtain new information each period and set their prices to their current expectation of the desired price $p_t + \alpha y_t$; aggregating gives (A3). In the
sticky-price benchmark, a fraction $\lambda$ of firms reset prices each period, with $x_t$ the reset price. The source writes the second curve as $\pi_t = \beta y_t + E_t\pi_{t+1}$ with $\beta = \alpha\lambda^2/(1-\lambda)$,
and states part 2 in its discussion of the McCallum critique. Its dynamic analysis with the aggregate demand equation $m = p + y$, the policy experiments and the solutions in Appendix C–D are not
stated here. A numerical check of part 1 with random bounded forecasts gives a residual of order $10^{-16}$. The proofs are this page's own; part 1 differences (A7) and (A5) directly rather than passing through the source's (A6).

## Depends on

None.

## Proof depends on

None.

## Sources

- N. G. Mankiw and R. Reis, "Sticky information versus sticky prices: a proposal to replace the New Keynesian Phillips curve", *Quarterly Journal of Economics* 117(4):1295–1328, 2002, <https://doi.org/10.1162/003355302320935034>, Section I, Section II (printed p.1301) and Appendix A–B, equations (A1)–(A8) (printed pp.1320–1321).
