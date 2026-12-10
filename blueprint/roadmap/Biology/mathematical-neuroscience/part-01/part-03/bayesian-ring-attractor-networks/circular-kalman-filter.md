# Circular Kalman filter

This page defines the circular Kalman filter. It is a continuous-time filter that tracks a belief about a head direction on the circle from noisy angular-velocity and direction observations, and it keeps the belief in the von Mises family.

**Generative model.** A head direction $\phi_t \in [-\pi, \pi)$ diffuses on the circle with prior angular-velocity precision $\kappa_\phi$: across a small step $\delta t$, $\phi_t$ is normal with mean $\phi_{t-\delta t}$ and variance $\delta t/\kappa_\phi$, wrapped onto the circle. Angular-velocity observations in a small step $\delta t$ are Gaussian, $v_t \mid \phi_t, \phi_{t - \delta t} \sim \mathcal{N}\bigl((\phi_t - \phi_{t-\delta t})/\delta t,\ 1/(\kappa_v \delta t)\bigr)$, and direction observations are von Mises, $z_t \mid \phi_t \sim \mathcal{VM}(\phi_t, \kappa_z \delta t)$. Here $\mathcal{VM}(\mu, \kappa)$ is the von Mises law on the circle with density proportional to $\exp(\kappa\cos(\phi - \mu))$, mean $\mu$ and precision (certainty) $\kappa$. The constants $\kappa_v$ and $\kappa_z$ are the precisions of the angular-velocity and direction observations.

**Definition.** Approximating the posterior by a von Mises law $\mathcal{VM}(\mu_t, \kappa_t)$ and projecting the filtering equations onto that family gives, in continuous time, the circular Kalman filter for the head-direction estimate $\mu_t$ and the certainty $\kappa_t$:
$$d\mu_t = \frac{\kappa_v}{\kappa_\phi + \kappa_v}\, v_t\, dt + \frac{\kappa_z}{\kappa_t} \sin(z_t - \mu_t)\, dt,$$
$$d\kappa_t = -\frac{f(\kappa_t)\, \kappa_t}{2(\kappa_\phi + \kappa_v)}\, dt + \kappa_z \cos(z_t - \mu_t)\, dt,$$
with $A(\kappa) = I_1(\kappa)/I_0(\kappa)$ ($I_0, I_1$ the modified Bessel functions of the first kind of order 0 and 1) and $f(\kappa) = A(\kappa)/\bigl(\kappa - A(\kappa) - \kappa A(\kappa)^2\bigr)$, an increasing nonlinearity built from $A$ that satisfies $f(\kappa) \to 2\kappa - 2$ as $\kappa \to \infty$. In the high-certainty regime this gives the quadratic decay
$$d\kappa_t \approx -\frac{\kappa_t^2 - \kappa_t}{\kappa_\phi + \kappa_v}\, dt + \kappa_z \cos(z_t - \mu_t)\, dt .$$

## Expansion

The drift of $\mu_t$ uses the posterior mean of the angular velocity, $\kappa_v v_t/(\kappa_\phi + \kappa_v)$, from combining the prior precision $\kappa_\phi$ with the observation precision $\kappa_v$; the residual uncertainty makes the direction diffuse with variance rate $1/(\kappa_\phi + \kappa_v)$, and for a concentrated von Mises law ($\mathrm{Var} \approx 1/\kappa$) this gives $d(1/\kappa) \approx dt/(\kappa_\phi + \kappa_v)$, i.e. the quadratic decay $\dot\kappa \approx -\kappa^2/(\kappa_\phi + \kappa_v)$.

## Sources

- A. Kutschireiter, M. A. Basnak, R. I. Wilson, J. Drugowitsch, "Bayesian inference in ring attractor networks", Proceedings of the National Academy of Sciences of the USA 120 (2023) e2210622120, Methods, Equations 8–11, <https://doi.org/10.1073/pnas.2210622120> (PMC9992764).
