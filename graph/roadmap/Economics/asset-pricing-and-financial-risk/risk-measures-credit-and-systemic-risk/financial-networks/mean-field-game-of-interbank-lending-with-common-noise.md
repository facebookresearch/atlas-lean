# Mean-field game of interbank lending with common noise

Consider the [interbank lending game](interbank-lending-game-and-the-systemic-event.md) with $a \ge 0$, $q > 0$, $\epsilon > 0$, $c > 0$, $q^2 \le \epsilon$, $\sigma > 0$ and $\rho \in [-1, 1]$, and its limit as $N \to \infty$. A representative bank with square-integrable initial reserve $\xi$, independent of the independent Brownian motions $W^0$ (common) and $W$ (idiosyncratic), faces a given process $m$ adapted to the filtration of $W^0$ and solves

$$
\inf_\alpha \, E\Big[ \int_0^T \Big( \frac{\alpha_t^2}{2} - q \alpha_t (m_t - X_t) + \frac{\epsilon}{2} (m_t - X_t)^2 \Big) dt + \frac{c}{2} (m_T - X_T)^2 \Big]
$$

subject to $dX_t$ $= [a (m_t - X_t) + \alpha_t] \, dt$ $+ \sigma (\rho \, dW^0_t + \sqrt{1 - \rho^2} \, dW_t)$, $X_0 = \xi$. A *mean-field game equilibrium* is a pair $(m, \hat\alpha)$ such that $\hat\alpha$ is optimal for $m$ and $m_t = E[X_t \mid (W^0_s)_{s \le t}]$ for the controlled state.

**Theorem.** Let $\eta$ solve $\dot\eta_t = 2(a + q)\eta_t + \eta_t^2 - (\epsilon - q^2)$ with $\eta_T = c$ on $[0, T]$.

1. $m_t = E[\xi] + \rho \sigma W^0_t$ and $\hat\alpha_t = (q + \eta_t)(m_t - X_t)$ form a mean-field game equilibrium.
2. $\eta$ is the pointwise limit as $N \to \infty$ of the closed-loop function $\eta^{(N)}$ of the [mean-field game of interbank lending](mean-field-game-of-interbank-lending-and-systemic-risk.md), so $\hat\alpha$ is the limit of the finite-$N$ closed-loop equilibrium strategies.
3. The optimal control of the McKean–Vlasov dynamics $dX_t = [a(E[X_t] - X_t) + \alpha(t, X_t)] \, dt + \sigma \, dW_t$ under the same costs has the same feedback ($\rho = 0$): here the mean-field game equilibrium and the McKean–Vlasov optimum coincide.


## Depends on

- [Interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): the costs and dynamics.
- [Mean-field game of interbank lending and systemic risk](mean-field-game-of-interbank-lending-and-systemic-risk.md): the finite-$N$ equilibria.

## Proof depends on


- [Riccati equations of the interbank lending game have explicit solutions](riccati-equations-of-the-interbank-lending-game-have-unique-solutions.md): existence of $\eta$, $\eta^{(N)}$ and $\varphi^{(N)}$ and their explicit form (part 2).
- Parts 1 and 3 use the prerequisites listed under Expansion.
- [An affine interbank adjoint solves the common-noise system at a consistent mean](affine-interbank-adjoint-solution.md)
- [Pointwise limit of the finite-bank closed-loop lending feedback](interbank-closed-loop-feedback-limit.md)

## Expansion

- Part 1: The [common-noise adjoint system](common-noise-interbank-adjoint-system.md) and its [affine solution](affine-interbank-adjoint-solution.md) exhibit a solution at the proposed conditional mean, including the affine adjoint and the conditional-mean fixed point. The stochastic maximum principle for the conditional linear-quadratic control problem, including the sufficiency step that makes the candidate feedback optimal for the fixed mean, remains a prerequisite for the standalone equilibrium result. The adjoint solvability result invoked in Section 5.1 from Carmona, Delarue and Lachapelle (2013) is distinct from the explicit construction at this particular consistent input.
- Part 2: The [closed-loop feedback limit](interbank-closed-loop-feedback-limit.md) gives both pointwise Riccati convergence and convergence of the feedback maps at fixed reserve inputs. It makes no claim about convergence along the controlled state processes.
- Part 3: The standalone coincidence result for $\rho=0$ still requires the McKean–Vlasov Pontryagin principle cited to Carmona and Delarue (2012). The model-specific argument must establish that the McKean–Vlasov adjoint has zero mean, that the correction to the mean-field game adjoint driver vanishes, and that the resulting feedback is optimal for the McKean–Vlasov problem.

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 5.1 (the three-step problem, the adjoint system (5.1)–(5.2), the ansatz (5.5), the Riccati equation (5.8) and $m_t = E[\xi] + \rho\sigma W^0_t$); Section 5.2 (the same $\eta$ by the conditional Hamilton–Jacobi–Bellman approach); Section 5.3 (the McKean–Vlasov dynamics (5.9) and the coincidence of the two solutions in this model).
