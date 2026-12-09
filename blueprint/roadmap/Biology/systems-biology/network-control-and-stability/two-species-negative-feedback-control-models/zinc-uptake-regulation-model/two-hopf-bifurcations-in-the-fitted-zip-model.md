# Two Hopf bifurcations in the fitted ZIP model

This page concerns the zinc uptake regulation model for ZIP transporters with parameters fitted to experimental data. It asks how the stability of the steady state changes as the external zinc concentration varies over the range that the plant tolerates.

**Model.** Zinc uptake in *Arabidopsis thaliana* roots is regulated by ZIP transporters whose gene is induced by a dimerizing activator, which is in turn sequestered by a zinc-sensing inhibitor. With transcription and translation quasi-stationary, the non-dimensional state $u = (u_1, u_2, u_3, u_4)$ (gene activity / transporter level, internal zinc, activator, inhibitor) satisfies

$$\frac{du_1}{dt} = \kappa u_3^2 (1 - u_1) - u_1, \qquad \frac{du_2}{dt} = u_1 f(\mu) - u_2,$$

$$\frac{du_3}{dt} = 1 - \gamma_1 u_3 u_4 - u_3, \qquad \frac{du_4}{dt} = \gamma_2 u_2 - \gamma_3 u_3 u_4 - (1 + \gamma_2 u_2) u_4,$$

where $f(\mu) = \mu/(\mu + K)$ is the zinc influx at external zinc concentration $\mu \ge 0$, and $\kappa, K, \gamma_1, \gamma_2, \gamma_3 > 0$.

**Steady state and Jacobian.** For each $\mu$, $u^*(\mu)$ is the unique steady state of the model in $\mathcal{S} = [0,1]^4$, that is, the point of $\mathcal{S}$ at which all four right-hand sides vanish. The Jacobian of the right-hand side with respect to $u$ is

$$J(u,\mu) = \begin{pmatrix} -\kappa u_3^2 - 1 & 0 & 2\kappa u_3 (1 - u_1) & 0 \\ f(\mu) & -1 & 0 & 0 \\ 0 & 0 & -\gamma_1 u_4 - 1 & -\gamma_1 u_3 \\ 0 & \gamma_2 (1 - u_4) & -\gamma_3 u_4 & -\gamma_3 u_3 - 1 - \gamma_2 u_2 \end{pmatrix},$$

and the eigenvalues of the Jacobian at the steady state are those of $J(u^*(\mu),\mu)$.

**Hopf bifurcation and critical values.** A Hopf bifurcation of $u^*(\mu)$ occurs at a value $\mu^*$ when a complex conjugate pair of eigenvalues of $J(u^*(\mu),\mu)$ crosses the imaginary axis at $\mu^*$ and a family of periodic orbits bifurcates from the steady state. The crossing is transversal when the derivative with respect to $\mu$ of the real part of the pair is nonzero at $\mu^*$. We write $\mu_1 < \mu_2$ for the two critical external zinc concentrations in $[0,30]$ at which $J(u^*(\mu),\mu)$ has a pair of purely imaginary eigenvalues; numerically $\mu_1 = 0.189537\ldots$ and $\mu_2 = 12.6432\ldots$.

**Theorem.** For the fitted values $K = 13$, $\kappa = 20$, $\gamma_1 = 380$, $\gamma_2 = 1000$, $\gamma_3 = 1672$ and $\mu \in [0, 30]$, the steady state $u^*(\mu)$ undergoes Hopf bifurcations at two critical external zinc concentrations $\mu_1 \approx 0.19$ and $\mu_2 \approx 12.6$: a complex pair of eigenvalues of the Jacobian crosses the imaginary axis transversally at each, while the other two eigenvalues stay real and negative.

## Expansion

The result is computer-assisted: the steady-state branch is continued numerically, and the eigenvalue crossings are computed along it.

## Sources

- J. Claus, M. Ptashnyk, A. Bohmann and A. Chavarría-Krauser, "Global Hopf Bifurcation in the ZIP regulatory system", arXiv:1401.5597 (2014), Section 3, local Hopf bifurcation theorem, <https://doi.org/10.48550/arXiv.1401.5597>.
