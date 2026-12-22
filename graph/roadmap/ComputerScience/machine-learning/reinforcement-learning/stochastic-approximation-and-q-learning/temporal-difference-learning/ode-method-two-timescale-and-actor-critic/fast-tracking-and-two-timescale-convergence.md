# Fast tracking and convergence of two-timescale stochastic approximation

The two-timescale convergence target is as follows.

Consider the coupled iterations in $\mathbb{R}^{d} \times \mathbb{R}^{k}$

$$
x_{n+1} = x_n + a_n \bigl( h(x_n, y_n) + M^{(1)}_{n+1} \bigr), \qquad y_{n+1} = y_n + b_n \bigl( g(x_n, y_n) + M^{(2)}_{n+1} \bigr),
$$

with $h, g$ Lipschitz, martingale-difference noises with bounded conditional second moments, and positive step sizes $a_n, b_n > 0$ satisfying $\sum_n a_n = \sum_n b_n = \infty$, $\sum_n (a_n^2 + b_n^2) < \infty$ and $b_n / a_n \to 0$. Because $b_n / a_n \to 0$, the iterate $x_n$ runs on the fast timescale and $y_n$ on the slow one. Assume $\sup_n (\|x_n\| + \|y_n\|) < \infty$ almost surely, that for each $y$ the ODE $\dot x = h(x, y)$ has a globally asymptotically stable equilibrium $\lambda(y)$ with $\lambda$ Lipschitz, and that $\dot y = g(\lambda(y), y)$ has a globally asymptotically stable equilibrium $y^*$. Then

$$
(x_n, y_n) \to \bigl( \lambda(y^*), \, y^* \bigr) \quad \text{almost surely.}
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Conditional expectation given a σ-field](../../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Is Globally Asymptotically Stable](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-globally-asymptotically-stable.md)

## Proof depends on

- [Affine interpolation and vanishing perturbations on bounded time intervals](affine-interpolation-and-window-perturbations.md)
- [Asymptotic pseudotrajectory of a semiflow](asymptotic-pseudotrajectory.md)
- [Characterization of asymptotic pseudotrajectories by translates of a path](limits-of-translated-paths.md)
- [Martingale differences give vanishing perturbations on bounded time intervals](martingale-noise-on-bounded-time-intervals.md)
- [Bounded iterates with vanishing perturbations track the mean flow](bounded-iterates-track-the-mean-flow.md)
- [Convergence of an asymptotic pseudotrajectory returning to an attraction basin](pseudotrajectory-convergence-in-an-attraction-basin.md)

## Expansion

1. Verify the vanishing perturbation condition on the clock $\sum_{i<n}a_i$ for the joint recursion with drift $(h(x,y),0)$, using $b_n/a_n\to0$.
2. Establish fast tracking $\|x_n-\lambda(y_n)\|\to0$ almost surely by identifying the possible limit points of the interpolation for this frozen slow coordinate.
3. On the clock $\sum_{i<n}b_i$, verify the perturbation condition for the reduced drift $g(\lambda(y),y)$ and use convergence in its attraction basin to obtain the joint limit.

## Sources

- For the two-timescale target: V. S. Borkar, [*Stochastic Approximation: A Dynamical Systems Viewpoint*](https://doi.org/10.1007/978-93-86279-38-5), Cambridge University Press and Hindustan Book Agency, 2008, Chapter 6 (Multiple Timescales), main two-timescale convergence theorem (not read; unverified).
- Earlier attribution: V. S. Borkar, *Stochastic approximation with two time scales*, Systems and Control Letters 29 (1997), pp. 291-294 (not read; unverified).
- For the single-timescale tools only: Michel Benaïm, [*Dynamics of stochastic approximation algorithms*](https://www.numdam.org/item/SPS_1999__33__1_0.pdf), Séminaire de Probabilités (Strasbourg) 33 (1999), §§4.1-4.2, Propositions 4.1 and 4.2, pp. 12-16, and §6.3, Theorem 6.9, p. 28.
