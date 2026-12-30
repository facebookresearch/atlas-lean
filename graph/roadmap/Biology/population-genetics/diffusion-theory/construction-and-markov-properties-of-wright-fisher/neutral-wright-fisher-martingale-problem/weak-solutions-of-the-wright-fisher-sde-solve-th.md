# Weak solutions of the Wright–Fisher SDE solve the Wright–Fisher martingale problem

Let $\alpha \in \mathbb{R}$ and $\theta_1, \theta_2 \ge 0$. On a filtered probability space with filtration $(\mathcal F_t)_{t\ge 0}$, let $W$ be a real Brownian motion for this filtration and $X$ a continuous, adapted process with paths in $[0, 1]$. Suppose that $X$ is a weak solution of the stochastic differential equation

$$dX_t = b(X_t)\, dt + \sigma(X_t)\, dW_t, \qquad t\ge 0,$$

where, for $x\in[0,1]$,

$$b(x) = \alpha x (1 - x) + \tfrac{1}{2}\bigl(\theta_1 (1 - x) - \theta_2 x\bigr), \qquad \sigma(x) = \sqrt{x(1 - x)}.$$

Then $X$ solves the Wright–Fisher martingale problem with selection and two-way mutation for the same filtration. For every real-valued $f\in C^2[0,1]$, with one-sided derivatives at the endpoints, the process

$$f(X_t)-f(X_0)-\int_0^t \left(b(X_s)f'(X_s)+\tfrac12 X_s(1-X_s)f''(X_s)\right)\,ds,\qquad t\ge 0,$$

is an $(\mathcal F_t)$-martingale. Each such $f$ can be extended to a function in $C^2_b(\mathbb R)$, the class of twice continuously differentiable real functions bounded together with their first two derivatives. Every such extension gives the same process.

## Depends on

- [Gluing two weak solutions over a common initial value and Brownian motion](../../../../../Probability/stochastic-calculus/stochastic-differential-equations/gluing-two-weak-solutions-over-a-common-initial.md)
- [Continuous differentiability on a set](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Generator of the Wright–Fisher diffusion with selection and mutation](../../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md)
- [Martingale problem for the Wright–Fisher diffusion with selection and two-way mutation](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)

## Proof depends on

- [Solutions of a stochastic differential equation solve the martingale problem](../../../../../Probability/markov-chains/martingale-problems/strong-solutions-solve-the-martingale-problem.md)
- [Locally polynomial maps have all differentiability orders](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/smoothness-of-polynomial-maps/locally-polynomial-maps-have-all-differentiabili.md)
- [Gluing $C^n$ functions on adjacent closed intervals](../../../../../Analysis/real-functions/differential-calculus/smooth-functions-and-higher-derivatives/cont-diff-on-piecewise-icc.md)
- [Heine–Borel theorem](../../../../../Topology/metric-spaces/heine-borel.md)
- [Continuous maps on a compact space are bounded](../../../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 5, Section 3 (stochastic equations and martingale problems).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer (1991), <https://doi.org/10.1007/978-1-4612-0949-2>, Chapter 5 (weak solutions).
- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Springer (1979) (martingale problems).
