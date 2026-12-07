# Unique steady state of the ZIP transporter model

This page concerns the steady states of the zinc uptake regulation model for ZIP transporters. It asks how many lie in the unit hypercube, where they lie, how they depend on the external zinc concentration, and how a scalar polynomial locates them.

**Model.** Zinc uptake in *Arabidopsis thaliana* roots is regulated by ZIP transporters whose gene is induced by a dimerizing activator, which is in turn sequestered by a zinc-sensing inhibitor. With transcription and translation quasi-stationary, the non-dimensional state $u = (u_1, u_2, u_3, u_4)$ (gene activity / transporter level, internal zinc, activator, inhibitor) satisfies

$$\frac{du_1}{dt} = \kappa u_3^2 (1 - u_1) - u_1, \qquad \frac{du_2}{dt} = u_1 f(\mu) - u_2,$$

$$\frac{du_3}{dt} = 1 - \gamma_1 u_3 u_4 - u_3, \qquad \frac{du_4}{dt} = \gamma_2 u_2 - \gamma_3 u_3 u_4 - (1 + \gamma_2 u_2) u_4,$$

where $f(\mu) = \mu/(\mu + K)$ is the zinc influx at external zinc concentration $\mu \ge 0$, and $\kappa, K, \gamma_1, \gamma_2, \gamma_3 > 0$.

Let $\mathcal{S} = [0,1]^4$. A steady state is a point $u$ at which all four right-hand sides vanish, and $u_3^*$ denotes the third component of a steady state $u^*(\mu)$. Let

$$\phi(x) = \gamma_3\kappa x^4 + \big(f\gamma_2(1+\gamma_1) + 1 - \gamma_3\big)\kappa x^3 + \big(\gamma_3 - \kappa - f\gamma_2\kappa\big)x^2 + (1 - \gamma_3)x - 1, \qquad f = f(\mu).$$

**Theorem.** For every positive parameter set there is exactly one steady state $u^*(\mu)$ in $\mathcal{S}$; it lies in the interior, depends smoothly on $\mu > 0$, and its third component $u_3^*$ is the unique root in $\big(\tfrac{1}{1+\gamma_1}, 1\big)$ of the quartic $\phi$.

## Expansion

Eliminating $u_1, u_2, u_4$ at equilibrium reduces the steady-state problem to the scalar quartic $\phi(u_3) = 0$; sign changes of $\phi$ on the interval and positivity of the Jacobian determinant give existence, uniqueness and smooth dependence on $\mu$.

## Sources

- J. Claus, M. Ptashnyk, A. Bohmann and A. Chavarría-Krauser, "Global Hopf Bifurcation in the ZIP regulatory system", arXiv:1401.5597 (2014), Section 2, Theorem 2.2, and Appendix B, Lemma B.1, <https://doi.org/10.48550/arXiv.1401.5597>.
