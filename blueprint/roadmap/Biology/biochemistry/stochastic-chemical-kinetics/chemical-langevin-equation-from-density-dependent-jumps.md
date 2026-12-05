# Chemical Langevin equation for density-dependent reaction networks

The chemical Langevin equation (CLE) is the Itô stochastic differential equation obtained by replacing each Poisson reaction-count increment in a density-dependent network by a state-dependent Gaussian diffusion with matched instantaneous mean and covariance.

**Definition.** Let a reaction network $(S, \mathcal{R})$ have $n = |S|$ species, $r = |\mathcal{R}|$ reactions, stoichiometric vectors $\zeta_j \in \mathbb{Z}^n$, smooth nonnegative macroscopic reaction rates $\rho_j \colon [0, \infty)^n \to [0, \infty)$, and system volume $\Omega > 0$. Let $W = (W_1, \dots, W_r)$ be a standard $r$-dimensional Wiener process.

The **chemical Langevin equation (CLE)** for the continuous concentration process $X(t) \in [0, \infty)^n$ is the Itô stochastic differential equation

$$dX(t) = \sum_{j=1}^r \zeta_j\, \rho_j(X(t))\, dt + \frac{1}{\sqrt{\Omega}} \sum_{j=1}^r \zeta_j\, \sqrt{\rho_j(X(t))}\, dW_j(t).$$

Equivalently, its drift vector is $F(x) = \sum_{j=1}^r \zeta_j \rho_j(x)$ and its state-dependent diffusion matrix is $\Omega^{-1} \sum_{j=1}^r \zeta_j \zeta_j^\top \rho_j(x)$.

**Domain caveat.** Because the real square root $\sqrt{\rho_j(x)}$ requires $\rho_j(x) \ge 0$ and loses Lipschitz regularity where $\rho_j(x) = 0$ (which can occur on $\partial[0, \infty)^n$ or inside the orthant), the real-valued CLE is well defined only up to the exit time from the open positivity domain $\{x \in (0, \infty)^n : \rho_j(x) > 0\ \forall j\}$ unless augmented by an explicit boundary rule or complex-valued extension.

## Depends on

- [Chemical master equation for stochastic reaction networks](chemical-master-equation.md)
- [Linear noise approximation of density-dependent reaction networks](../../systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/linear-noise-approximation-of-density-dependent-reaction-networks.md)

## Proof depends on

None.

## Sources

- D. T. Gillespie, "The chemical Langevin equation", *The Journal of Chemical Physics* 113(1) (2000), 297–306, Sec. III, Eq. (23). <https://doi.org/10.1063/1.481811>
- D. Schnoerr, G. Sanguinetti, and R. Grima, "Approximation and inference methods for stochastic biochemical kinetics—a tutorial review", *Journal of Physics A: Mathematical and Theoretical* 50(9) (2017), 093001, Sec. 4. <https://doi.org/10.1088/1751-8121/aa54d9>
