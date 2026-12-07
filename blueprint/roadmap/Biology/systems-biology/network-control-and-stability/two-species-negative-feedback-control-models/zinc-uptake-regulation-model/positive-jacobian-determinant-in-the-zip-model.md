# Positive Jacobian determinant in the ZIP model

This page concerns the linearization of the zinc uptake regulation model for ZIP transporters at its steady state. It asks for the sign of the determinant of the Jacobian matrix there.

**Model.** Zinc uptake in *Arabidopsis thaliana* roots is regulated by ZIP transporters whose gene is induced by a dimerizing activator, which is in turn sequestered by a zinc-sensing inhibitor. With transcription and translation quasi-stationary, the non-dimensional state $u = (u_1, u_2, u_3, u_4)$ (gene activity / transporter level, internal zinc, activator, inhibitor) satisfies

$$\frac{du_1}{dt} = \kappa u_3^2 (1 - u_1) - u_1, \qquad \frac{du_2}{dt} = u_1 f(\mu) - u_2,$$

$$\frac{du_3}{dt} = 1 - \gamma_1 u_3 u_4 - u_3, \qquad \frac{du_4}{dt} = \gamma_2 u_2 - \gamma_3 u_3 u_4 - (1 + \gamma_2 u_2) u_4,$$

where $f(\mu) = \mu/(\mu + K)$ is the zinc influx at external zinc concentration $\mu \ge 0$, and $\kappa, K, \gamma_1, \gamma_2, \gamma_3 > 0$.

Let $\mathcal{S} = [0,1]^4$, and let $u^*$ be a steady state of the model in $\mathcal{S}$, that is, a point at which all four right-hand sides vanish. The Jacobian matrix of the right-hand side with respect to $u$ is

$$J(u,\mu) = \begin{pmatrix} -\kappa u_3^2 - 1 & 0 & 2\kappa u_3 (1 - u_1) & 0 \\ f(\mu) & -1 & 0 & 0 \\ 0 & 0 & -\gamma_1 u_4 - 1 & -\gamma_1 u_3 \\ 0 & \gamma_2 (1 - u_4) & -\gamma_3 u_4 & -\gamma_3 u_3 - 1 - \gamma_2 u_2 \end{pmatrix}.$$

**Lemma.** For every positive parameter set, the Jacobian determinant at $u^*$ is strictly positive, that is, $\det J(u^*, \mu) > 0$.

## Sources

- J. Claus, M. Ptashnyk, A. Bohmann and A. Chavarría-Krauser, "Global Hopf Bifurcation in the ZIP regulatory system", arXiv:1401.5597 (2014), Appendix B, Lemma B.2, <https://doi.org/10.48550/arXiv.1401.5597>.
