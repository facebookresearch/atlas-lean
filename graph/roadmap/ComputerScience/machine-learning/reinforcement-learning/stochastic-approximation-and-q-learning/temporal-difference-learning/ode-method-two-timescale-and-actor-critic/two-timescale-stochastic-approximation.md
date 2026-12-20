# Two-timescale stochastic approximation

Coupled stochastic approximations on a fast and a slow timescale converge to the equilibrium of the slow ODE evaluated at the fast equilibrium map, as if the fast iterate had already settled.

**Theorem (two-timescale stochastic approximation).** Consider the coupled iterations in $\mathbb{R}^{d} \times \mathbb{R}^{k}$

$$
x_{n+1} = x_n + a_n \bigl( h(x_n, y_n) + M^{(1)}_{n+1} \bigr), \qquad y_{n+1} = y_n + b_n \bigl( g(x_n, y_n) + M^{(2)}_{n+1} \bigr),
$$

with $h, g$ Lipschitz, martingale-difference noises with bounded conditional second moments, and positive step sizes $a_n, b_n > 0$ satisfying $\sum_n a_n = \sum_n b_n = \infty$, $\sum_n (a_n^2 + b_n^2) < \infty$ and $b_n / a_n \to 0$. Because $b_n / a_n \to 0$, the iterate $x_n$ runs on the fast timescale and $y_n$ on the slow one. Assume $\sup_n (\|x_n\| + \|y_n\|) < \infty$ almost surely, that for each $y$ the ODE $\dot x = h(x, y)$ has a globally asymptotically stable equilibrium $\lambda(y)$ with $\lambda$ Lipschitz, and that $\dot y = g(\lambda(y), y)$ has a globally asymptotically stable equilibrium $y^*$. Then

$$
(x_n, y_n) \to \bigl( \lambda(y^*), \, y^* \bigr) \quad \text{almost surely.}
$$

## Expansion

On the fast timescale $\sum a_n$, the slow iterate is quasi-static because $b_n / a_n \to 0$, so $(x_n, y_n)$ tracks the ODE $\dot x = h(x, y)$, $\dot y = 0$, whose limit set is $\{(\lambda(y), y)\}$; hence $\|x_n - \lambda(y_n)\| \to 0$. On the slow timescale, $y_n$ is then a stochastic approximation of $\dot y = g(\lambda(y), y)$ with a vanishing perturbation, and the standard ODE method gives convergence to $y^*$. The theorem goes back to Borkar (1997). Pages needed: the tracking lemma for the fast iterate, the Hirsch-type lemma for asymptotic pseudotrajectories with vanishing perturbation, and the single-timescale ODE convergence theorem.

## Depends on

- [Asynchronous stochastic approximation: convergence by box shrinking](../asynchronous-stochastic-approximation-convergence-by-box-shr.md)

## Proof depends on

- [Asynchronous stochastic approximation: convergence by box shrinking](../asynchronous-stochastic-approximation-convergence-by-box-shr.md)

## Sources

- V. S. Borkar, *Stochastic Approximation: A Dynamical Systems Viewpoint*, Cambridge University Press and Hindustan Book Agency, 2008, Chapter 6 (Multiple Timescales), main two-timescale convergence theorem. <https://doi.org/10.1007/978-93-86279-38-5>
