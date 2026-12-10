# Calvo staggered pricing and the New Keynesian Phillips curve

Combining the log-linearized Calvo optimal reset-price recursion with the aggregate price-index identity around a zero-inflation steady state yields the forward-looking New Keynesian Phillips curve linking current inflation to expected future inflation and real marginal cost.

Consider a discrete-time economy with discount factor $\beta \in (0, 1)$, Calvo price-stickiness parameter $\theta \in (0, 1)$, log aggregate price index $p_t$, inflation $\pi_t = p_t - p_{t-1}$, log optimal reset price $p_t^*$, and log-deviation of real marginal cost $\widehat{mc}_t$. Fix a date $t\ge1$ on a filtered probability space with information $\mathcal F_s$ at date $s$. All four processes are integrable at every date; for $s\le t$, $p_s$, $\pi_s$ and $\widehat{mc}_s$ are $\mathcal F_t$-measurable. All equalities between random variables hold almost surely. Assume the inflation identity and both log-linearized Calvo pricing identities at every date $s\ge1$; the latter two are displayed at $t$ below.

1. **Aggregate price-index law of motion:** $\pi_t = (1 - \theta)(p_t^* - p_{t-1})$.
2. **Optimal reset-price recursion:**

    $$
    p_t^* - p_{t-1} = (1 - \beta \theta) \sum_{k=0}^{\infty} (\beta \theta)^k \mathbb{E}_t\bigl[\widehat{mc}_{t+k} + p_{t+k} - p_{t-1}\bigr],
    $$

    assuming a constant $M$ with $\mathbb{E}_t[|\widehat{mc}_{t+k}|] \le M$ and $\mathbb{E}_t[|\pi_{t+k}|] \le M$ almost surely for every $k \ge 0$.

**Theorem (Woodford 2003; Clarida–Galí–Gertler 1999).**

1. Eliminating $p_t^* - p_{t-1}$ between (1) and (2) yields the marginal-cost New Keynesian Phillips curve

    $$
    \pi_t = \beta \mathbb{E}_t[\pi_{t+1}] + \lambda_{\mathrm{pc}} \widehat{mc}_t, \qquad \lambda_{\mathrm{pc}} = \frac{(1 - \theta)(1 - \beta \theta)}{\theta} > 0.
    $$

2. When real marginal cost is proportional to the output gap $x_t$ ($\widehat{mc}_t = \Theta x_t$ with $\Theta > 0$), inflation satisfies

    $$
    \pi_t = \beta \mathbb{E}_t[\pi_{t+1}] + \kappa x_t, \qquad \kappa = \lambda_{\mathrm{pc}} \Theta > 0.
    $$

## Sources

- Michael Woodford, *Interest and Prices: Foundations of a Theory of Monetary Policy*, Princeton University Press, 2003, [doi:10.2307/j.ctv30pnvmf](https://doi.org/10.2307/j.ctv30pnvmf), Chapter 3, Section 2.1 (pp. 177–188).
- Richard Clarida, Jordi Galí, and Mark Gertler, "The Science of Monetary Policy: A New Keynesian Perspective", *Journal of Economic Literature* 37(4):1661–1707, 1999, [doi:10.1257/jel.37.4.1661](https://doi.org/10.1257/jel.37.4.1661), Section 2 (Equation (2.2), p. 1665).
- Guillermo A. Calvo, "Staggered prices in a utility-maximizing framework", *Journal of Monetary Economics* 12(3):383–398, 1983, [doi:10.1016/0304-3932(83)90060-0](https://doi.org/10.1016/0304-3932(83)90060-0), Sections 2–3 (pp. 384–392, continuous-time origin).
