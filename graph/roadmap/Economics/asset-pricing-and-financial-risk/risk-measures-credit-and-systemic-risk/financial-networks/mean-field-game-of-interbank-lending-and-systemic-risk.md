# Mean-field game of interbank lending and systemic risk

Consider the [interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): log-reserves $X^i$ with lending rate $a$, volatility $\sigma$ and common-noise correlation $\rho$, costs $J^i$ with parameters $q, \epsilon, c$ ($q^2 \le \epsilon$), the default level $D < 0$ and the systemic event $\{ \min_{0 \le t \le T} \bar X_t \le D \}$.

**Theorem.**

1. (Closed-loop Nash equilibrium.) Let $\eta$ be the solution on $[0, T]$ of the Riccati equation $\dot\eta_t = 2(a + q)\eta_t + (1 - 1/N^2)\eta_t^2 - (\epsilon - q^2)$ with $\eta_T = c$. Then the Markovian strategies $\hat\alpha^i_t = (q + (1 - 1/N)\eta_t)(\bar X_t - X^i_t)$ form a Nash equilibrium. The value functions are $V^i(t, x) = \frac{\eta_t}{2} (\bar x - x^i)^2 + \mu_t$ with $\mu_t$ $= \frac{1}{2} \sigma^2 (1 - \rho^2)(1 - 1/N) \int_t^T \eta_s \, ds$.
2. (Open-loop Nash equilibrium.) Let $\varphi$ solve $\dot\varphi_t$ $= 2(a + (1 - \frac{1}{2N})q)\varphi_t + (1 - 1/N)\varphi_t^2$ $- (\epsilon - q^2)$ with $\varphi_T = c$. Then $\alpha^i_t = (q + (1 - 1/N)\varphi_t)(\bar X_t - X^i_t)$ is an open-loop Nash equilibrium.
3. (Systemic risk in equilibrium.) In each equilibrium of parts 1 and 2 the controls have the form $\alpha^i_t = k_t (\bar X_t - X^i_t)$ with the same deterministic $k_t$ for all banks, so $\sum_i \alpha^i_t = 0$ and $d\bar X_t$ $= \sigma \rho \, dW^0_t$ $+ \frac{\sigma \sqrt{1 - \rho^2}}{N} \sum_{i=1}^N dW^i_t$, as without control. Hence, with $X^i_0 = 0$, the probability of the systemic event is the one without control, given in [probability of the systemic event without control](probability-of-the-systemic-event-without-control.md).

In the closed-loop equilibrium the reserves follow $dX^i_t$ $= (a + q + (1 - 1/N)\eta_t)(\bar X_t - X^i_t) \, dt$ $+ \sigma(\rho \, dW^0_t + \sqrt{1 - \rho^2} \, dW^i_t)$, as if the banks lent to each other at the larger effective rate $a + q + (1 - 1/N)\eta_t$. By part 3 and the formula without control, borrowing from and lending to the central bank leaves the probability of the systemic event unchanged, and with a common noise ($\rho \ne 0$) that probability stays bounded away from zero as $N \to \infty$.

## Depends on

- [Interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): the model, the costs, the equilibrium notions and the systemic event.
- [Probability of the systemic event without control](probability-of-the-systemic-event-without-control.md): the probability that part 3 carries over to the equilibria.

## Proof depends on

- [Riccati equations of the interbank lending game have explicit solutions](riccati-equations-of-the-interbank-lending-game-have-unique-solutions.md): $\eta$ and $\varphi$ exist on $[0, T]$, with explicit formulas.
- The proof uses the prerequisites listed under Expansion.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–3, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- Verification for linear-quadratic stochastic differential games: the Hamilton–Jacobi–Bellman system with quadratic value functions gives a closed-loop Nash equilibrium (part 1), and the stochastic maximum principle with an affine adjoint ansatz gives an open-loop one (part 2).

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 1 (model (1.1)–(1.6) and default level), Section 3.1 (open-loop equilibrium, Riccati equation (3.14), controls (3.15)), Sections 3.2–3.3 (closed-loop equilibrium, Riccati equation (3.31), strategies (3.29), value functions (3.28) and (3.33)) and Section 4 (items 1–3: the average reserve (3.11) is the uncontrolled one of Section 2.4, and the effective rate (4.1)).
