# Asymptotic stability of the ZIP periodic orbits

This page concerns the periodic orbits on the path that joins the two Hopf points of the fitted zinc uptake regulation model for ZIP transporters. It asks whether nearby trajectories are attracted to these orbits.

**Model.** Zinc uptake in *Arabidopsis thaliana* roots is regulated by ZIP transporters whose gene is induced by a dimerizing activator, which is in turn sequestered by a zinc-sensing inhibitor. With transcription and translation quasi-stationary, the non-dimensional state $u = (u_1, u_2, u_3, u_4)$ (gene activity / transporter level, internal zinc, activator, inhibitor) satisfies

$$\frac{du_1}{dt} = \kappa u_3^2 (1 - u_1) - u_1, \qquad \frac{du_2}{dt} = u_1 f(\mu) - u_2,$$

$$\frac{du_3}{dt} = 1 - \gamma_1 u_3 u_4 - u_3, \qquad \frac{du_4}{dt} = \gamma_2 u_2 - \gamma_3 u_3 u_4 - (1 + \gamma_2 u_2) u_4,$$

where $f(\mu) = \mu/(\mu + K)$ is the zinc influx at external zinc concentration $\mu \ge 0$, and $\kappa, K, \gamma_1, \gamma_2, \gamma_3 > 0$.

**Fitted parameters.** Fix the fitted values $K = 13$, $\kappa = 20$, $\gamma_1 = 380$, $\gamma_2 = 1000$, $\gamma_3 = 1672$, and let $\mu \in [0, 30]$. For each $\mu$, $u^*(\mu)$ is the unique steady state of the model in $\mathcal{S} = [0,1]^4$, the point of $\mathcal{S}$ at which all four right-hand sides vanish. The Jacobian of the right-hand side with respect to $u$ is

$$J(u,\mu) = \begin{pmatrix} -\kappa u_3^2 - 1 & 0 & 2\kappa u_3 (1 - u_1) & 0 \\ f(\mu) & -1 & 0 & 0 \\ 0 & 0 & -\gamma_1 u_4 - 1 & -\gamma_1 u_3 \\ 0 & \gamma_2 (1 - u_4) & -\gamma_3 u_4 & -\gamma_3 u_3 - 1 - \gamma_2 u_2 \end{pmatrix}.$$

**Hopf points and the path.** Let $\mu_1 < \mu_2$ be the two critical external zinc concentrations in $[0,30]$ at which a complex pair of eigenvalues of $J(u^*(\mu),\mu)$ crosses the imaginary axis and $u^*(\mu)$ undergoes a Hopf bifurcation, that is, a family of periodic orbits bifurcates from the steady state. Numerically $\mu_1 = 0.189537\ldots \approx 0.19$ and $\mu_2 = 12.6432\ldots \approx 12.6$. The two Hopf points are $(u^*(\mu_1), \mu_1)$ and $(u^*(\mu_2), \mu_2)$. They are joined by a continuous path of periodic orbits, a connected one-parameter family of periodic solutions of the model with the parameter $\mu$.

**Asymptotic stability.** A periodic orbit is asymptotically stable when trajectories that start near the orbit converge to the orbit as $t \to \infty$.

**Theorem.** For the fitted parameter values, consider the periodic orbits of the continuous path that connects the Hopf points $(u^*(\mu_1), \mu_1)$ and $(u^*(\mu_2), \mu_2)$: the orbits are asymptotically stable.

## Expansion

Floquet multipliers computed from the monodromy matrix (one equal to $1$, the rest in $(0,1)$) show stability. Biologically the stable oscillations produce potentially toxic zinc peaks.

## Sources

- J. Claus, M. Ptashnyk, A. Bohmann and A. Chavarría-Krauser, "Global Hopf Bifurcation in the ZIP regulatory system", arXiv:1401.5597 (2014), Section 6, Floquet stability theorem, <https://doi.org/10.48550/arXiv.1401.5597>.
