# Interbank lending open-loop Nash equilibrium

This page concerns the finite-player stochastic differential game in which banks with interbank lending also borrow from or lend to a central bank under a quadratic cost, and asks for a Nash equilibrium among open-loop strategies.

There are $N \ge 2$ banks over a horizon $[0, T]$, $T > 0$. Bank $i$ has log-reserve $X^i_t$, and $\bar X_t = \frac{1}{N} \sum_{j=1}^N X^j_t$ is the average log-reserve. The log-reserves follow
$$dX^i_t = \big(a(\bar X_t - X^i_t) + \alpha^i_t\big) \, dt + \sigma\big(\rho \, dW^0_t + \sqrt{1 - \rho^2} \, dW^i_t\big), \quad i = 1, \dots, N,$$
where $W^0, W^1, \dots, W^N$ are independent standard Brownian motions ($W^0$ is the common noise), $a \ge 0$ is the interbank lending rate, $\sigma > 0$ the volatility, $|\rho| \le 1$ the correlation, and $\alpha^i_t$ is the rate at which bank $i$ borrows from ($\alpha^i_t > 0$) or lends to ($\alpha^i_t < 0$) a central bank. Bank $i$ chooses $\alpha^i$ to minimize the cost
$$J^i(\alpha^1, \dots, \alpha^N) = \mathbb{E}\Big[\int_0^T \Big(\tfrac{1}{2}(\alpha^i_t)^2 - q \alpha^i_t (\bar X_t - X^i_t) + \tfrac{\epsilon}{2}(\bar X_t - X^i_t)^2\Big) dt + \tfrac{c}{2}(\bar X_T - X^i_T)^2\Big],$$
with parameters $q > 0$, $\epsilon > 0$, $c > 0$ and $q^2 \le \epsilon$.

An open-loop Nash equilibrium is a family of adapted control processes $\alpha^i$ with $\mathbb{E} \int_0^T |\alpha^i_t| \, dt < \infty$ such that no bank $i$ can lower its cost $J^i$ by replacing its own process $\alpha^i$ with another such process while the processes of the other banks stay fixed.

**Theorem.** Let $\varphi_t$, $0 \le t \le T$, be the solution on $[0, T]$ of the Riccati equation $\dot\varphi_t$ $= 2(a + (1 - \frac{1}{2N})q)\varphi_t + (1 - 1/N)\varphi_t^2$ $- (\epsilon - q^2)$ with $\varphi_T = c$. Then $\alpha^i_t = (q + (1 - 1/N)\varphi_t)(\bar X_t - X^i_t)$ is an open-loop Nash equilibrium.

## Depends on

- [Interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): the model, the costs and the open-loop equilibrium notion.

## Proof depends on

- [Riccati equations of the interbank lending game have explicit solutions](riccati-equations-of-the-interbank-lending-game-have-unique-solutions.md): $\varphi$ exists on $[0, T]$, with an explicit formula.

## Expansion

- Prove the verification step for linear-quadratic stochastic differential games: the stochastic maximum principle with an affine adjoint ansatz gives an open-loop Nash equilibrium (used without proof in Carmona–Fouque–Sun, Section 3.1).

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 3.1 (open-loop equilibrium: Riccati equation (3.14), controls (3.15)).
