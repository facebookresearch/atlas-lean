# Systemic risk is unchanged in lending equilibria

This page asks how the equilibrium borrowing and lending with a central bank, in the interbank lending game, affects the average log-reserve of the banks and the probability of the systemic event that this average falls to a default level.

There are $N \ge 2$ banks over a horizon $[0, T]$, $T > 0$. Bank $i$ has log-reserve $X^i_t$, and $\bar X_t = \frac{1}{N} \sum_{j=1}^N X^j_t$ is the average log-reserve. The log-reserves follow
$$dX^i_t = \big(a(\bar X_t - X^i_t) + \alpha^i_t\big) \, dt + \sigma\big(\rho \, dW^0_t + \sqrt{1 - \rho^2} \, dW^i_t\big), \quad i = 1, \dots, N,$$
where $W^0, W^1, \dots, W^N$ are independent standard Brownian motions ($W^0$ is the common noise), $a \ge 0$ is the interbank lending rate, $\sigma > 0$ the volatility, $|\rho| \le 1$ the correlation, and $\alpha^i_t$ is the rate at which bank $i$ borrows from ($\alpha^i_t > 0$) or lends to ($\alpha^i_t < 0$) a central bank. Bank $i$ chooses $\alpha^i$ to minimize the cost
$$J^i(\alpha^1, \dots, \alpha^N) = \mathbb{E}\Big[\int_0^T \Big(\tfrac{1}{2}(\alpha^i_t)^2 - q \alpha^i_t (\bar X_t - X^i_t) + \tfrac{\epsilon}{2}(\bar X_t - X^i_t)^2\Big) dt + \tfrac{c}{2}(\bar X_T - X^i_T)^2\Big],$$
with parameters $q > 0$, $\epsilon > 0$, $c > 0$ and $q^2 \le \epsilon$.

The default level is a number $D < 0$, and the systemic event is $\{ \min_{0 \le t \le T} \bar X_t \le D \}$. Let $\eta_t$, $0 \le t \le T$, be the solution on $[0, T]$ of the Riccati equation $\dot\eta_t = 2(a + q)\eta_t + (1 - 1/N^2)\eta_t^2 - (\epsilon - q^2)$ with $\eta_T = c$, and let $\varphi_t$, $0 \le t \le T$, be the solution on $[0, T]$ of the Riccati equation $\dot\varphi_t$ $= 2(a + (1 - \frac{1}{2N})q)\varphi_t + (1 - 1/N)\varphi_t^2$ $- (\epsilon - q^2)$ with $\varphi_T = c$. The closed-loop Nash equilibrium is the one of [Interbank lending closed-loop Nash equilibrium](interbank-lending-closed-loop-nash-equilibrium.md), with controls $\hat\alpha^i_t = (q + (1 - 1/N)\eta_t)(\bar X_t - X^i_t)$; the open-loop Nash equilibrium is the one of [Interbank lending open-loop Nash equilibrium](interbank-lending-open-loop-nash-equilibrium.md), with controls $\alpha^i_t = (q + (1 - 1/N)\varphi_t)(\bar X_t - X^i_t)$. Let $k_t = q + (1 - 1/N)\eta_t$ for the closed-loop equilibrium and $k_t = q + (1 - 1/N)\varphi_t$ for the open-loop one.

**Theorem.** In each of these two equilibria the controls have the form $\alpha^i_t = k_t (\bar X_t - X^i_t)$ with the same deterministic $k_t$ for all banks, so $\sum_i \alpha^i_t = 0$ and $d\bar X_t$ $= \sigma \rho \, dW^0_t$ $+ \frac{\sigma \sqrt{1 - \rho^2}}{N} \sum_{i=1}^N dW^i_t$, as without control. Hence, with $X^i_0 = 0$, the probability of the systemic event is the one without control, given in [probability of the systemic event without control](probability-of-the-systemic-event-without-control.md).

## Depends on

- [Interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): the model, the costs and the systemic event.
- [Probability of the systemic event without control](probability-of-the-systemic-event-without-control.md): the probability that carries over to the equilibria.
- [Interbank lending closed-loop Nash equilibrium](interbank-lending-closed-loop-nash-equilibrium.md): the closed-loop equilibrium.
- [Interbank lending open-loop Nash equilibrium](interbank-lending-open-loop-nash-equilibrium.md): the open-loop equilibrium.

## Proof depends on

- [Interbank lending closed-loop Nash equilibrium](interbank-lending-closed-loop-nash-equilibrium.md): the form of the closed-loop controls.
- [Interbank lending open-loop Nash equilibrium](interbank-lending-open-loop-nash-equilibrium.md): the form of the open-loop controls.

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 3.1 (equation (3.11), the average reserve in equilibrium), Section 3.4 (the same average for both equilibria) and Section 4, item 1 (the average is the uncontrolled one of Section 2.4).
