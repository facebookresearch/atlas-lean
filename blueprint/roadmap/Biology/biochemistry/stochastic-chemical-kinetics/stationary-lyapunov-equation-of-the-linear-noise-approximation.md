# Stationary Lyapunov equation of the linear noise approximation

At a locally asymptotically stable equilibrium $x^*$ of a density-dependent reaction network where the Jacobian $J = DF(x^*)$ is Hurwitz, the transient LNA covariance matrix converges to the unique symmetric positive semidefinite solution $\Sigma^*$ of the continuous-time Lyapunov fluctuation–dissipation equation $J \Sigma^* + \Sigma^* J^\top + B = 0$.

**Setting.** Consider the linear noise approximation of a density-dependent reaction network with stoichiometry matrix $S \in \mathbb{R}^{n \times r}$, smooth macroscopic reaction rates $\rho(x) \in [0, \infty)^r$, deterministic drift $F(x) = S\rho(x)$, equilibrium $x^*$ ($F(x^*) = 0$), Jacobian $J = DF(x^*) \in \mathbb{R}^{n \times n}$, and diffusion matrix

$$B = S\,\operatorname{diag}(\rho_1(x^*), \dots, \rho_r(x^*))\, S^\top \succeq 0.$$

Suppose $J$ is **Hurwitz** (every complex eigenvalue $\lambda$ of $J$ satisfies $\operatorname{Re}(\lambda) < 0$).

**Theorem (Stationary LNA fluctuation–dissipation relation).**

1. **Existence and uniqueness:** The continuous-time algebraic Lyapunov equation

$$J \Sigma^* + \Sigma^* J^\top + B = 0$$

has a unique matrix solution $\Sigma^* \in \mathbb{R}^{n \times n}$, given explicitly by the convergent integral

$$\Sigma^* = \int_0^\infty e^{J t}\, B\, e^{J^\top t}\, dt,$$

which is symmetric and positive semidefinite ($\Sigma^* = (\Sigma^*)^\top \succeq 0$).

2. **Global convergence of transient LNA covariance:** For every initial symmetric positive semidefinite covariance $\Sigma(0) \succeq 0$, the solution of the LNA covariance ODE $\dot{\Sigma} = J\Sigma + \Sigma J^\top + B$ satisfies $\lim_{t \to \infty} \Sigma(t) = \Sigma^*$ exponentially fast.

If the stoichiometric network possesses nontrivial linear conservation laws ($c^\top S = 0$), then $J$ has zero eigenvalues on the full space and the theorem applies after reducing to independent dynamic coordinates on the stoichiometric compatibility class. The same existence, uniqueness, and convergence statement holds for any symmetric positive semidefinite diffusion matrix $B \succeq 0$, including countable compound-Poisson jump-size kernels $B = \sum_{m} \zeta_m \zeta_m^\top \rho_m(x^*)$ with finite second jump moment.

## Depends on

- [Linear noise approximation of density-dependent reaction networks](../../systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/linear-noise-approximation-of-density-dependent-reaction-networks.md)

## Proof depends on

- [Linear noise approximation of density-dependent reaction networks](../../systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/linear-noise-approximation-of-density-dependent-reaction-networks.md)

## Sources

- J. Elf and M. Ehrenberg, "Fast Evaluation of Fluctuations in Biochemical Networks With the Linear Noise Approximation", *Genome Research* 13(11) (2003), 2475–2484, Sec. "The Linear Noise Approximation". <https://doi.org/10.1101/gr.1196503>
- J. Paulsson, "Summing up the noise in gene networks", *Nature* 427 (2004), 415–418, Box 1 (fluctuation–dissipation matrix equation). <https://doi.org/10.1038/nature02257>
- N. G. van Kampen, *Stochastic Processes in Physics and Chemistry*, 3rd ed., Elsevier (2007), Ch. X, §§10.2–10.4. <https://doi.org/10.1016/B978-0-444-52965-7.X5000-4>
