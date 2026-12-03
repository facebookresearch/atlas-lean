# Mean-field game of interbank lending with common noise

Consider the [interbank lending game](interbank-lending-game-and-the-systemic-event.md) with $a \ge 0$, $q > 0$, $\epsilon > 0$, $c > 0$, $q^2 \le \epsilon$, $\sigma > 0$ and $\rho \in [-1, 1]$, and its limit as $N \to \infty$. A representative bank with square-integrable initial reserve $\xi$, independent of the independent Brownian motions $W^0$ (common) and $W$ (idiosyncratic), faces a given process $m$ adapted to the filtration of $W^0$ and solves

$$
\inf_\alpha \, E\Big[ \int_0^T \Big( \frac{\alpha_t^2}{2} - q \alpha_t (m_t - X_t) + \frac{\epsilon}{2} (m_t - X_t)^2 \Big) dt + \frac{c}{2} (m_T - X_T)^2 \Big]
$$

subject to $dX_t$ $= [a (m_t - X_t) + \alpha_t] \, dt$ $+ \sigma (\rho \, dW^0_t + \sqrt{1 - \rho^2} \, dW_t)$, $X_0 = \xi$. A *mean-field game equilibrium* is a pair $(m, \hat\alpha)$ such that $\hat\alpha$ is optimal for $m$ and $m_t = E[X_t \mid (W^0_s)_{s \le t}]$ for the controlled state.

**Theorem.** Let $\eta$ solve $\dot\eta_t = 2(a + q)\eta_t + \eta_t^2 - (\epsilon - q^2)$ with $\eta_T = c$ on $[0, T]$.

1. $m_t = E[\xi] + \rho \sigma W^0_t$ and $\hat\alpha_t = (q + \eta_t)(m_t - X_t)$ form a mean-field game equilibrium.
2. $\eta$ is the pointwise limit as $N \to \infty$ of both the closed-loop function $\eta^{(N)}$ and the open-loop function $\varphi^{(N)}$ of the [mean-field game of interbank lending](mean-field-game-of-interbank-lending-and-systemic-risk.md), so $\hat\alpha$ is the limit of the finite-$N$ equilibrium strategies.
3. The optimal control of the McKean–Vlasov dynamics $dX_t = [a(E[X_t] - X_t) + \alpha(t, X_t)] \, dt + \sigma \, dW_t$ under the same costs has the same feedback ($\rho = 0$): here the mean-field game equilibrium and the McKean–Vlasov optimum coincide.

*Proof of part 2.* By [Riccati equations of the interbank lending game have explicit solutions](riccati-equations-of-the-interbank-lending-game-have-unique-solutions.md), $\eta$ is the solution with $A = a + q$, $B = 1$, $C = \epsilon - q^2$, and $\eta^{(N)}$, $\varphi^{(N)}$ are the solutions with $(A, B) = (a + q, 1 - 1/N^2)$ and $(a + (1 - \frac{1}{2N}) q, 1 - 1/N)$. For $B > 0$ the explicit solution $y_t = (r_+ - r_- h_t)/(1 - h_t)$ depends continuously on $(A, B)$ in $A > 0$, $B > 0$: $r_\pm$, $\sqrt{A^2 + BC}$ and $\kappa = (c - r_+)/(c - r_-)$ are continuous there, and $1 - h_t \ge 1 - \max(\kappa, 0) > 0$ for $t \le T$. The parameters converge to $(a + q, 1)$. $\square$

## Depends on

- [Interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): the costs and dynamics.
- [Mean-field game of interbank lending and systemic risk](mean-field-game-of-interbank-lending-and-systemic-risk.md): the finite-$N$ equilibria.

## Proof depends on

- [Riccati equations of the interbank lending game have explicit solutions](riccati-equations-of-the-interbank-lending-game-have-unique-solutions.md): existence of $\eta$, $\eta^{(N)}$ and $\varphi^{(N)}$ and their explicit form (part 2).
- Parts 1 and 3 use the prerequisites listed under Expansion.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–3, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- The stochastic maximum principle for the conditional (common-noise) linear-quadratic control problem and the existence of a solution of the adjoint forward-backward system, which the source takes from Carmona, Delarue and Lachapelle (2013); with it, the affine ansatz $Y_t = -\eta_t (m_t - X_t)$ and the conditional means give part 1.
- The Pontryagin principle for McKean–Vlasov control (Carmona and Delarue, 2012), with which the vanishing mean of the adjoint process removes the correction to the mean-field game adjoint equation (part 3).

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 5.1 (the three-step problem, the adjoint system (5.1)–(5.2), the ansatz (5.5), the Riccati equation (5.8) and $m_t = E[\xi] + \rho\sigma W^0_t$); Section 5.2 (the same $\eta$ by the conditional Hamilton–Jacobi–Bellman approach); Section 5.3 (the McKean–Vlasov dynamics (5.9) and the coincidence of the two solutions in this model).
