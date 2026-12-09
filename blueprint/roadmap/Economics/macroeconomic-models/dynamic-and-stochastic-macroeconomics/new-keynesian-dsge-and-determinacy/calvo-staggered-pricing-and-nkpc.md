# Calvo staggered pricing and the New Keynesian Phillips curve

Combining the log-linearized Calvo optimal reset-price recursion with the aggregate price-index identity around a zero-inflation steady state yields the forward-looking New Keynesian Phillips curve linking current inflation to expected future inflation and real marginal cost.

Consider a discrete-time economy with discount factor $\beta \in (0, 1)$, Calvo price-stickiness parameter $\theta \in (0, 1)$, log aggregate price index $p_t$, inflation $\pi_t = p_t - p_{t-1}$, log optimal reset price $p_t^*$, and log-deviation of real marginal cost $\widehat{mc}_t$. Around a symmetric zero-inflation steady state, first-order log-linearization of Calvo staggered price setting yields two linear identities:

1. **Aggregate price-index law of motion:** $\pi_t = (1 - \theta)(p_t^* - p_{t-1})$.
2. **Optimal reset-price recursion:**

    $$
    p_t^* - p_{t-1} = (1 - \beta \theta) \sum_{k=0}^{\infty} (\beta \theta)^k \mathbb{E}_t\bigl[\widehat{mc}_{t+k} + p_{t+k} - p_{t-1}\bigr],
    $$

    assuming uniformly bounded conditional expectations $\mathbb{E}_t[|\widehat{mc}_{t+k}|] \le M$ and $\mathbb{E}_t[|\pi_{t+k}|] \le M$ almost surely (ensuring absolute convergence).

**Theorem (Woodford 2003; Clarida–Galí–Gertler 1999).**

1. Eliminating $p_t^* - p_{t-1}$ between (1) and (2) yields the marginal-cost New Keynesian Phillips curve

    $$
    \pi_t = \beta \mathbb{E}_t[\pi_{t+1}] + \lambda_{\mathrm{pc}} \widehat{mc}_t, \qquad \lambda_{\mathrm{pc}} = \frac{(1 - \theta)(1 - \beta \theta)}{\theta} > 0.
    $$

2. When real marginal cost is proportional to the output gap $x_t$ ($\widehat{mc}_t = \Theta x_t$ with $\Theta > 0$), inflation satisfies

    $$
    \pi_t = \beta \mathbb{E}_t[\pi_{t+1}] + \kappa x_t, \qquad \kappa = \lambda_{\mathrm{pc}} \Theta > 0.
    $$

**Proof sketch.** Separating the $k = 0$ term from (2) and applying the law of iterated expectations gives

$$
p_t^* - p_{t-1} = (1 - \beta \theta) \widehat{mc}_t + \pi_t + \beta \theta \mathbb{E}_t[p_{t+1}^* - p_t].
$$

Substituting $p_t^* - p_{t-1} = \pi_t / (1 - \theta)$ and $p_{t+1}^* - p_t = \pi_{t+1} / (1 - \theta)$ from (1) and collecting terms yields

$$
\frac{\theta}{1 - \theta} \pi_t = (1 - \beta \theta) \widehat{mc}_t + \frac{\beta \theta}{1 - \theta} \mathbb{E}_t[\pi_{t+1}].
$$

Multiplying through by $(1 - \theta) / \theta > 0$ gives the NKPC.

## Depends on

None.

## Proof depends on

None.

## Sources

- Michael Woodford, *Interest and Prices: Foundations of a Theory of Monetary Policy*, Princeton University Press, 2003, [doi:10.2307/j.ctv30pnvmf](https://doi.org/10.2307/j.ctv30pnvmf), Chapter 3, Section 2.1 (pp. 177–188).
- Richard Clarida, Jordi Galí, and Mark Gertler, "The Science of Monetary Policy: A New Keynesian Perspective", *Journal of Economic Literature* 37(4):1661–1707, 1999, [doi:10.1257/jel.37.4.1661](https://doi.org/10.1257/jel.37.4.1661), Section 2 (Equation (2.2), p. 1665).
- Guillermo A. Calvo, "Staggered prices in a utility-maximizing framework", *Journal of Monetary Economics* 12(3):383–398, 1983, [doi:10.1016/0304-3932(83)90060-0](https://doi.org/10.1016/0304-3932(83)90060-0), Sections 2–3 (pp. 384–392, continuous-time origin).
