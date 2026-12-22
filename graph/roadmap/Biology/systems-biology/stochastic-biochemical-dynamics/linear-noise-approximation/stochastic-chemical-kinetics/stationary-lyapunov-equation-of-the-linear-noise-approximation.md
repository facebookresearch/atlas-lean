# Stationary Lyapunov equation of the linear noise approximation

At a locally asymptotically stable equilibrium $x^*$ of a density-dependent reaction network where the Jacobian $J = DF(x^*)$ is Hurwitz, the LNA fluctuation is an Ornstein–Uhlenbeck process, so its stationary covariance is the Ornstein–Uhlenbeck one: the unique solution $\Sigma^*$ of the Lyapunov equation $J \Sigma^* + \Sigma^* J^\top + B = 0$.

**Setting.** Consider the linear noise approximation of a density-dependent reaction network with stoichiometry matrix $S \in \mathbb{R}^{n \times r}$, smooth macroscopic reaction rates $\rho(x) \in [0, \infty)^r$, deterministic drift $F(x) = S\rho(x)$, equilibrium $x^*$ ($F(x^*) = 0$), Jacobian $J = DF(x^*) \in \mathbb{R}^{n \times n}$, and diffusion matrix

$$B = S\,\operatorname{diag}(\rho_1(x^*), \dots, \rho_r(x^*))\, S^\top \succeq 0.$$

Suppose $J$ is **Hurwitz** (every complex eigenvalue $\lambda$ of $J$ satisfies $\operatorname{Re}(\lambda) < 0$).

**Theorem (Stationary LNA fluctuation–dissipation relation).** At $x^*$ the LNA fluctuation $d\xi = J \xi\, dt + E\, dW$, with $W$ a Wiener process and $E E^\top = B$, is a linear stochastic system with Hurwitz drift matrix $A = J$ and $B B^\top$ replaced by $B$. Hence, by the [Lyapunov theorem for linear stochastic systems](../../../../../Probability/stochastic-calculus/multidimensional-ornstein-uhlenbeck-process/stationary-law-of-a-linear-stochastic-differential-equation-and-the-lyapunov-equation.md), the LNA's stationary covariance is the unique solution

$$\Sigma^* = \int_0^\infty e^{J t}\, B\, e^{J^\top t}\, dt$$

of $J \Sigma^* + \Sigma^* J^\top + B = 0$, and the solution of the LNA covariance ODE $\dot{\Sigma} = J\Sigma + \Sigma J^\top + B$ from any symmetric positive semidefinite $\Sigma(0)$ converges to $\Sigma^*$ exponentially fast, by the same variation-of-constants formula $\Sigma(t) = e^{J t} \Sigma(0) e^{J^\top t} + \int_0^t e^{J s} B e^{J^\top s}\, ds$.

If the network has nontrivial linear conservation laws ($c^\top S = 0$), then $J$ has zero eigenvalues on the full space, and the theorem applies to the independent dynamic coordinates on the stoichiometric compatibility class provided the Jacobian of the reduced system is Hurwitz.

## Depends on

- [Stationary law of a linear stochastic differential equation and the Lyapunov equation](../../../../../Probability/stochastic-calculus/multidimensional-ornstein-uhlenbeck-process/stationary-law-of-a-linear-stochastic-differential-equation-and-the-lyapunov-equation.md)
- [Linear noise approximation of density-dependent reaction networks](../linear-noise-approximation-of-density-dependent-reaction-networks.md)

## Proof depends on

- [Stationary law of a linear stochastic differential equation and the Lyapunov equation](../../../../../Probability/stochastic-calculus/multidimensional-ornstein-uhlenbeck-process/stationary-law-of-a-linear-stochastic-differential-equation-and-the-lyapunov-equation.md)
- [Linear noise approximation of density-dependent reaction networks](../linear-noise-approximation-of-density-dependent-reaction-networks.md)

## Sources

- J. Elf and M. Ehrenberg, "Fast Evaluation of Fluctuations in Biochemical Networks With the Linear Noise Approximation", *Genome Research* 13(11) (2003), 2475–2484, Sec. "The Linear Noise Approximation". <https://doi.org/10.1101/gr.1196503>
- J. Paulsson, "Summing up the noise in gene networks", *Nature* 427 (2004), 415–418, Supplementary Information, Eq. (S4) (fluctuation–dissipation matrix equation). <https://doi.org/10.1038/nature02257>
- N. G. van Kampen, *Stochastic Processes in Physics and Chemistry*, 3rd ed., Elsevier (2007), Ch. X, §§10.2–10.4. <https://doi.org/10.1016/B978-0-444-52965-7.X5000-4>
