# Numerical methods for stochastic differential equations

Time-stepping schemes for an Itô stochastic differential equation $dX_t = a(t, X_t)\,dt + b(t, X_t)\,dB_t$ produce approximations $\widehat X$ on a grid of step $\Delta$. Their accuracy is measured pathwise (strong order) or in law (weak order). Monte Carlo estimates of $\mathbb{E}\,f(X_T)$ combine the discretization bias with sampling error, and multilevel Monte Carlo balances the two across a hierarchy of grids.

- [Strong and weak order of convergence](strong-and-weak-order-of-convergence.md)
- [Strong convergence of the Euler–Maruyama scheme](euler-maruyama-strong-convergence.md)
- [Complexity of multilevel Monte Carlo](multilevel-monte-carlo-complexity.md)
- [Higher-order and weak convergence of SDE time-stepping schemes](higher-order-and-weak-convergence-of-sde-schemes.md)

## Related topics

- [Strong solutions of SDEs with Lipschitz coefficients](../../../Probability/stochastic-calculus/sde-lipschitz-exists-unique.md): the solutions these schemes approximate.
- [Euler method](../euler-method/README.md): the deterministic scheme that Euler–Maruyama extends, of order one.
- [Langevin Monte Carlo](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/langevin-monte-carlo/README.md): the Euler–Maruyama discretization of the Langevin diffusion, used as a sampler.
- [Ornstein–Uhlenbeck process](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/README.md): a linear SDE with explicit Gaussian transitions, a standard test case for schemes.

## Sources

- D. J. Higham, An algorithmic introduction to numerical simulation of stochastic differential equations, *SIAM Review* 43 (2001), 525–546, author copy <https://www.maths.ed.ac.uk/~dhigham/Publications/P42.pdf>: §§4–6.
- A. B. Owen, *Monte Carlo theory, methods and examples*, book in progress, <https://artowen.su.domains/mc/>, Chapter 6 (Processes), <https://artowen.su.domains/mc/Ch-processes.pdf>: §6.5 (Stochastic differential equations).
