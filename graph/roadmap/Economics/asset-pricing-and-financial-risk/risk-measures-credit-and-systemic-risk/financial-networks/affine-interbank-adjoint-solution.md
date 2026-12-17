# An affine interbank adjoint solves the common-noise system at a consistent mean

Use the parameters, initial reserve, Brownian motions, and filtrations of the common-noise interbank adjoint system. Let $\eta$ be the continuously differentiable Riccati solution on $[0,T]$ with $\dot\eta_t=2(a+q)\eta_t+\eta_t^2-(\epsilon-q^2)$ and $\eta_T=c$. Put $m_t=\mathbb E[\xi]+\rho\sigma W^0_t$ and let $X$ solve the linear equation

$$
dX_t=(a+q+\eta_t)(m_t-X_t)\,dt+\sigma\rho\,dW^0_t+\sigma\sqrt{1-\rho^2}\,dW_t,\qquad X_0=\xi.
$$

Then $X$, together with $Y_t=\eta_t(X_t-m_t)$, $Z^0_t=0$, and $Z_t=\sigma\sqrt{1-\rho^2}\,\eta_t$, solves the adjoint system with input $m$. This solution is consistent: for each $t\in[0,T]$, $\mathbb E[X_t\mid\mathcal G_t]=m_t$ almost surely.

## Depends on

- [The common-noise interbank adjoint system](common-noise-interbank-adjoint-system.md)
- [Riccati equations of the interbank lending game have explicit solutions](riccati-equations-of-the-interbank-lending-game-have-unique-solutions.md)

## Proof depends on

None.

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, Communications in Mathematical Sciences 13(4) (2015), 911–933, doi:10.4310/CMS.2015.v13.n4.a4, Section 5.1, equations (5.1)–(5.2), (5.4)–(5.8) and the conditional-mean formula after (5.8), pp. 929–930.
