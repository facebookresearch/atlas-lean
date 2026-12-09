# Well-posedness of the ZIP transporter model

This page concerns the zinc uptake regulation model for ZIP transporters in *Arabidopsis thaliana* roots. It asks whether solutions that start in the unit hypercube exist for all time, are unique, and remain in that hypercube.

**Model.** Zinc uptake in *Arabidopsis thaliana* roots is regulated by ZIP transporters whose gene is induced by a dimerizing activator, which is in turn sequestered by a zinc-sensing inhibitor. With transcription and translation quasi-stationary, the non-dimensional state $u = (u_1, u_2, u_3, u_4)$ (gene activity / transporter level, internal zinc, activator, inhibitor) satisfies

$$\frac{du_1}{dt} = \kappa u_3^2 (1 - u_1) - u_1, \qquad \frac{du_2}{dt} = u_1 f(\mu) - u_2,$$

$$\frac{du_3}{dt} = 1 - \gamma_1 u_3 u_4 - u_3, \qquad \frac{du_4}{dt} = \gamma_2 u_2 - \gamma_3 u_3 u_4 - (1 + \gamma_2 u_2) u_4,$$

where $f(\mu) = \mu/(\mu + K)$ is the zinc influx at external zinc concentration $\mu \ge 0$, and $\kappa, K, \gamma_1, \gamma_2, \gamma_3 > 0$.

**Theorem.** For every initial value in $\mathcal{S} = [0,1]^4$ there is a unique global solution, and it stays in $\mathcal{S}$.

## Sources

- J. Claus, M. Ptashnyk, A. Bohmann and A. Chavarría-Krauser, "Global Hopf Bifurcation in the ZIP regulatory system", arXiv:1401.5597 (2014), Section 2, Theorem 2.1 (proof in Appendix A), <https://doi.org/10.48550/arXiv.1401.5597>.
