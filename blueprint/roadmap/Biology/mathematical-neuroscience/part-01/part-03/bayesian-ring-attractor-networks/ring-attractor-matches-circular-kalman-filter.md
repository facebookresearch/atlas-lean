# Ring attractor matches circular Kalman filter

This page asks how a rate network with ring-shaped recurrent weights can hold a head-direction belief in its activity bump. It also asks which recurrent weights, input and global inhibition make the phase and amplitude of the bump follow the circular Kalman filter.

**Circular Kalman filter.** A head direction $\phi_t \in [-\pi, \pi)$ diffuses on the circle with prior angular-velocity precision $\kappa_\phi$. Angular-velocity observations are Gaussian, $v_t \mid \phi_t, \phi_{t - \delta t} \sim \mathcal{N}\bigl((\phi_t - \phi_{t-\delta t})/\delta t,\ 1/(\kappa_v \delta t)\bigr)$, and direction observations are von Mises, $z_t \mid \phi_t \sim \mathcal{VM}(\phi_t, \kappa_z \delta t)$. Here $\mathcal{VM}(\mu, \kappa)$ is the von Mises law with density proportional to $\exp(\kappa\cos(\phi - \mu))$. Approximating the posterior by $\mathcal{VM}(\mu_t, \kappa_t)$, the circular Kalman filter is
$$d\mu_t = \frac{\kappa_v}{\kappa_\phi + \kappa_v}\, v_t\, dt + \frac{\kappa_z}{\kappa_t} \sin(z_t - \mu_t)\, dt,$$
$$d\kappa_t = -\frac{f(\kappa_t)\, \kappa_t}{2(\kappa_\phi + \kappa_v)}\, dt + \kappa_z \cos(z_t - \mu_t)\, dt,$$
with $A(\kappa) = I_1(\kappa)/I_0(\kappa)$ ($I_0, I_1$ the modified Bessel functions of the first kind of order 0 and 1) and $f(\kappa) = A(\kappa)/\bigl(\kappa - A(\kappa) - \kappa A(\kappa)^2\bigr)$, an increasing nonlinearity built from $A$.

**Network.** The network has $N$ neurons with preferred directions $\phi_i$ and activity vector $r_t \in \mathbb{R}^N$. It evolves as $dr_t = -\frac1\tau r_t\, dt - g(r_t)\, r_t\, dt + W(v_t)\, r_t\, dt + I^{\mathrm{ext}}_t$. Here $\tau$ is the leak time constant. The recurrent weights are $W(v_t) = w_{\mathrm{const}} \mathbf{1}\mathbf{1}^\top/N + w_{\mathrm{sym}} W^{\cos} + w_{\mathrm{asym}}(v_t)\, W^{\sin}$, with $\mathbf{1}$ the all-ones vector, $W^{\cos}_{ij} = \tfrac{2}{N}\cos(\phi_i - \phi_j)$, $W^{\sin}_{ij} = \tfrac{2}{N}\sin(\phi_i - \phi_j)$, a symmetric strength $w_{\mathrm{sym}}$ and an asymmetric strength $w_{\mathrm{asym}}(v_t)$ set by the angular-velocity observation. The term $g(r_t) \ge 0$ is a global activity-dependent decay. The input $I^{\mathrm{ext}}_t$ has entries $I_t \cos(\Phi_t - \phi_i)$, a cosine input of amplitude $I_t$ in the time bin $dt$ peaked at $\Phi_t$. The phase $\mu_t$ and amplitude $\kappa_t$ of the first Fourier mode of $r_t$ are read as the von Mises mean and certainty, and $\kappa(r_t)$ denotes this amplitude as a function of the activity.

**Theorem.** A rate network as above with $N \to \infty$ neurons encodes $(\mu_t, \kappa_t)$ in the phase and amplitude of its first Fourier mode, which evolve as
$$d\mu_t = w_{\mathrm{asym}}(v_t)\, dt + \frac{I_t}{\kappa_t} \sin(\Phi_t - \mu_t), \qquad d\kappa_t = \Bigl(w_{\mathrm{sym}} - \frac1\tau\Bigr)\kappa_t\, dt - g(r_t)\, \kappa_t\, dt + I_t \cos(\Phi_t - \mu_t).$$
These match the circular Kalman filter exactly when $w_{\mathrm{asym}}(v_t) = \kappa_v v_t/(\kappa_\phi + \kappa_v)$, $I_t = \kappa_z\, dt$ with $\Phi_t = z_t$, $w_{\mathrm{sym}} = 1/\tau$, and $g(r_t) = f(\kappa(r_t))/(2(\kappa_\phi + \kappa_v))$, i.e. global inhibition that grows with bump amplitude.

## Expansion

A classical ring attractor keeps a fixed bump amplitude, so it cannot represent certainty; with the parameters above the amplitude grows with confirmatory input and shrinks with conflicting input or in darkness, and in the quadratic regime one can take $w_{\mathrm{sym}} - 1/\tau = 1/(\kappa_\phi + \kappa_v)$ and inhibition linear in amplitude, $g = \kappa/(\kappa_\phi + \kappa_v)$, so without input the amplitude relaxes to a fixed value and the network is again an attractor network (a Bayesian ring attractor) whose amplitude reflects the balance between evidence and diffusion.

## Sources

- A. Kutschireiter, M. A. Basnak, R. I. Wilson, J. Drugowitsch, "Bayesian inference in ring attractor networks", Proceedings of the National Academy of Sciences of the USA 120 (2023) e2210622120, Methods, "Network Model" (Equations 12–13) and "Network parameters for Bayesian inference", <https://doi.org/10.1073/pnas.2210622120> (PMC9992764).
