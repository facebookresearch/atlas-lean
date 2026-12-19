# Density of the time to ruin from zero initial surplus

In the setting of the [time to ruin](time-to-ruin-and-its-laplace-transform.md), with initial surplus $u = 0$, the time to ruin conditional on ruin, $T_0 \mid T_0 < \infty$, has the density

$$w_c(0, t) = c\, e^{-\lambda t} p_1(ct) + \sum_{n=1}^\infty \frac{\lambda^n t^{n-1} e^{-\lambda t}}{n!} \int_0^{ct} y\, p^{n*}(ct - y)\, p_1(y)\, dy, \qquad t > 0,$$

where $p_1$ is the equilibrium density and $p^{n*}$ the $n$-fold convolution of the claim density.

## Depends on

- [Time to ruin and its Laplace transform](time-to-ruin-and-its-laplace-transform.md): $T_0$, $p_1$ and the model.

## Proof depends on

- [Transform identity for the root of Lundberg's equation](transform-identity-for-the-root-of-lundberg-s-equation.md): applied with $f = p_1$, which is a nonnegative density, so its transform is finite. It shows that the function on the right-hand side has Laplace transform $\tilde p_1(\rho(\delta))$ for every $\delta > 0$.
- [Laplace transform of the time to ruin from zero surplus](laplace-transform-of-the-time-to-ruin-from-zero-surplus.md): $\tilde p_1(\rho(\delta)) = \phi_\delta(0)/\psi(0)$ $= \mathbb E[e^{-\delta T_0} \mid T_0 < \infty]$ for $\delta > 0$.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transforms-at-the-nonnegative-integers/laplace-values-at-integers-determine-finite-measures.md): applied to the finite measures $e^{-t}\, \Pr(T_0 \in dt \mid T_0 < \infty)$ and $e^{-t} g(t)\, dt$ on $[0, \infty)$, whose transforms agree at every $k = 0, 1, 2, \dots$ (take $\delta = k + 1$), it identifies $g$ as the conditional density.

## Sources

- D. C. M. Dickson and G. E. Willmot, "The density of the time to ruin in the classical Poisson risk model", *ASTIN Bulletin* 35(1):45–60, 2005, <https://doi.org/10.2143/AST.35.1.583165>, Section 3, equation (5).
