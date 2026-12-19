# Stability of stochastic optimal growth with unbounded shocks

In one-sector stochastic optimal growth with multiplicative productivity shocks whose density is positive on the whole half-line, optimal income is a Markov process with a unique invariant distribution, and the law of income converges to it from every initial condition.

**Setting.** Income evolves as $y_{t+1}=f(y_t-c_t)\,\varepsilon_{t+1}$ with $0\le c_t\le y_t$ and $y_0>0$, and the planner maximizes $\mathbb{E}\sum_{t\ge0}\beta^tu(c_t)$, $\beta\in(0,1)$. Assume: $u:\mathbb{R}_+\to\mathbb{R}$ is strictly increasing, strictly concave, continuously differentiable on $(0,\infty)$ with $u'(0^+)=\infty$; $f:\mathbb{R}_+\to\mathbb{R}_+$ is strictly increasing, strictly concave, continuously differentiable on $(0,\infty)$, with $f(0)=0$, $f'(0^+)=\infty$ and $f'(\infty)=0$; the shocks $\varepsilon_t$ are independent and identically distributed with a density $\varphi$ that is strictly positive on $(0,\infty)$, and

$$
\mathbb{E}\,\varepsilon<\infty,\qquad \mathbb{E}\,\varepsilon^{-1}<\infty.
$$

Let $\sigma$ be the optimal consumption policy and $Q$ the transition function of $y_{t+1}=f(y_t-\sigma(y_t))\varepsilon_{t+1}$ on $S=(0,\infty)$.

**Theorem (Stachurski 2002).** The adjoint operator $T^*$ of $Q$ has exactly one invariant distribution $\psi^*$ on $(0,\infty)$; $\psi^*$ has a density, and for every initial distribution $\psi$ on $(0,\infty)$ the iterates $(T^*)^m\psi$ converge to $\psi^*$ in total variation.

## Depends on

- [Adjoint Markov operator on distributions](adjoint-markov-operator-on-distributions.md)

## Proof depends on

None.

## Expansion

- Establish the optimal policy and Euler equation, and show $0<\sigma(y)<y$ with savings increasing in $y$.
- Because $\varphi>0$ everywhere, the kernel has a positive density, so the chain is irreducible and aperiodic on $(0,\infty)$.
- Build a Lyapunov function such as $w(y)=y+(u'\circ\sigma)(y)^{1/2}$ using the Euler equation and $\mathbb{E}\varepsilon^{-1}<\infty$ to control drift both toward zero and toward infinity.
- Apply a drift-and-minorization theorem for density kernels to obtain existence, uniqueness and total-variation stability.

## Sources

- [Stachurski, Stochastic optimal growth with unbounded shock, Journal of Economic Theory 106 (2002)](https://doi.org/10.1006/jeth.2001.2842)
