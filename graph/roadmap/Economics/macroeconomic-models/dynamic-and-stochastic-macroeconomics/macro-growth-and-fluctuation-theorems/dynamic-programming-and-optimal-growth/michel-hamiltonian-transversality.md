# Michel's vanishing Hamiltonian transversality condition

For autonomous discounted optimal control problems on an infinite horizon with finite optimal value, the maximized present-value Hamiltonian along an optimal path tends to zero, a transversality condition that holds without any growth or sign assumption on the state.

**Setting.** States $x(t)\in\mathbb{R}^n$, controls $v(t)\in V\subseteq\mathbb{R}^m$, dynamics $\dot x=f(x,v)$ with $x(0)=x_0$, and objective

$$
J(x,v)=\int_0^\infty e^{-\rho t}F(x(t),v(t))\,dt,\qquad \rho>0.
$$

The functions $F$ and $f$ are continuous with continuous partial derivatives in $x$; controls are piecewise continuous and states absolutely continuous. A pair $(x^*,v^*)$ is optimal if $J(x^*,v^*)$ converges to a finite value that is at least $J(x,v)$ for every admissible pair whose integral converges. The present-value Hamiltonian is $H(x,v,p,\lambda_0,t)=\lambda_0e^{-\rho t}F(x,v)+p\cdot f(x,v)$.

**Theorem (Michel 1982).** If $(x^*,v^*)$ is optimal, there exist $\lambda_0\in\{0,1\}$ and an absolutely continuous costate $p(t)$ with $(\lambda_0,p(t))\ne0$ such that $v^*(t)$ maximizes $H(x^*(t),\cdot,p(t),\lambda_0,t)$ over $V$, $\dot p=-\partial_xH$ almost everywhere, and the maximized Hamiltonian $\mathcal{H}(t)=H(x^*(t),v^*(t),p(t),\lambda_0,t)$ satisfies

$$
\lim_{t\to\infty}\mathcal{H}(t)=0.
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- Reparametrize time on finite horizons $[0,T]$ and apply the finite-horizon maximum principle with a free terminal time, obtaining multipliers for each $T$.
- Use autonomy to show $\frac{d}{dt}\mathcal{H}(t)=-\lambda_0\rho e^{-\rho t}F(x^*(t),v^*(t))$, so $\mathcal{H}(t)=\lambda_0\rho\int_t^\infty e^{-\rho s}F(x^*(s),v^*(s))\,ds$ once the limit exists.
- Normalize the multipliers, extract a convergent subsequence as $T\to\infty$, and conclude that the right side tends to zero because the optimal value is finite.

## Sources

- [Michel, On the transversality condition in infinite horizon optimal problems, Econometrica 50 (1982)](https://doi.org/10.2307/1912772)
