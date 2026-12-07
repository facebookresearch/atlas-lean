# Price paths in three Phillips-curve models

Let $\lambda \in (0, 1)$ and $\alpha > 0$, put $\beta = \alpha\lambda^2/(1 - \lambda) > 0$, and close each model with the aggregate demand relation $m_t = p_t + y_t$, where $m_t$ is exogenous nominal demand,
$p_t$ the log price level, $y_t$ output and $\pi_t = p_t - p_{t-1}$.

1. *Backward-looking model.* If $\pi_t = \beta y_t + \pi_{t-1}$, then $(1 + \beta)p_t = 2p_{t-1} - p_{t-2} + \beta m_t$, the source's (A9), whose characteristic roots $(1 \pm \sqrt{-\beta})/(1 + \beta)$ are complex.
2. *Sticky-price model.* If $\pi_t = \beta y_t + E_t\pi_{t+1}$, then $E_tp_{t+1} - (2 + \beta)p_t + p_{t-1} = -\beta m_t$, the source's (A10). Let $\theta \in (0, 1)$ be the smaller root of $x^2 - (2 + \beta)x + 1$, so that
    $(1 - \theta)^2/\theta = \beta$. If $E_tm_{t+i}$ is bounded in $i$ for each $t$, the process

    $$p_t = \theta p_{t-1} + (1 - \theta)^2\sum_{i\ge0}\theta^iE_tm_{t+i}$$

    of the source's (A13) satisfies (A10) at every $t$.

3. *Sticky-information model, a demand drop.* Suppose the price level satisfies the source's (A14),

    $$p_t = \lambda\sum_{j\ge0}(1 - \lambda)^jE_{t-j}[(1 - \alpha)p_t + \alpha m_t],$$

    and that $m_t = c$ for $t < 0$ and $m_t = 0$ for $t \ge 0$, the change unanticipated before date $0$ and known with certainty from date $0$ on, so that $E_{t-j}p_t = E_{t-j}m_t = c$ for $j > t$. Then, for $t \ge 0$,

    $$p_t = \frac{c(1 - \lambda)^{t+1}}{1 - (1 - \alpha)\bigl(1 - (1 - \lambda)^{t+1}\bigr)},$$

    the source's (A16), with $c = -\log 0.9$ in its experiment.

*Proof.*

- *Part 1.* Substitute $y_t = m_t - p_t$ into $p_t - p_{t-1} = \beta y_t + p_{t-1} - p_{t-2}$. The characteristic polynomial $(1 + \beta)x^2 - 2x + 1$ has discriminant $-4\beta < 0$.
- *Part 2.* Substituting $y_t = m_t - p_t$ into the Phillips curve gives (A10). The roots of $x^2 - (2 + \beta)x + 1$ are positive with product $1$, and $\theta + 1/\theta = 2 + \beta$ gives
    $(1 - \theta)^2/\theta = \beta$. Put $S_t = \sum_{i\ge0}\theta^iE_tm_{t+i}$, which converges, and satisfies $S_t = m_t + \theta E_tS_{t+1}$. Then $E_tp_{t+1} = \theta p_t + (1 - \theta)^2(S_t - m_t)/\theta$, and
    $p_{t-1} = (p_t - (1 - \theta)^2S_t)/\theta$, so the left side of (A10) is

    $$(\theta + 1/\theta - 2 - \beta)p_t - \frac{(1 - \theta)^2}{\theta}m_t = -\beta m_t .$$

- *Part 3.* For $j \le t$, price setters updated at or after date $0$ and, with no further uncertainty, expect $p_t$ exactly and $m_t = 0$; for $j > t$ they expect $c$ for both. So

    $$p_t = (1 - \alpha)\bigl(1 - (1 - \lambda)^{t+1}\bigr)p_t + c(1 - \lambda)^{t+1},$$

    and the coefficient of $p_t$ on the right is below $1$. $\square$

The source solves its three policy experiments by these steps in its Appendix C, the sticky-price model by the lag-operator method that selects the
root inside the unit circle; this page states that the selected process solves (A10), not that it is the only solution. Its solutions for the other
experiments, (A17)–(A19), follow the same steps and are not stated here, nor are its simulations.

## Depends on

- [Sticky-information and sticky-price Phillips curves](sticky-information-and-sticky-price-phillips-curves.md)

## Proof depends on

None.

## Sources

- N. G. Mankiw and R. Reis, "Sticky information versus sticky prices: a proposal to replace the New Keynesian Phillips curve", *Quarterly Journal of Economics* 117(4):1295–1328, 2002, <https://doi.org/10.1162/003355302320935034>, Section II, the aggregate demand relation and the two benchmark models (pp.1301–1302), and Appendix C, equations (A9)–(A16) (pp.1321–1323).
