# Product of von Mises densities

This page concerns how one noisy direction observation updates a von Mises belief about head direction, written in the vector form of the belief. It asks whether that update is exact Bayes or an approximation.

**Setting.** $\mathcal{VM}(\mu, \kappa)$ denotes the von Mises law on the circle $[-\pi, \pi)$ with density proportional to $\exp(\kappa\cos(\phi - \mu))$, mean $\mu$ and precision (certainty) $\kappa \ge 0$. Represent the belief $\mathcal{VM}(\mu, \kappa)$ as the vector $\kappa (\cos\mu, \sin\mu)$, its parameter vector (natural parameters), whose polar coordinates are $(\mu, \kappa)$. A direction observation $z_t$ made in a small step $\delta t$ is von Mises, $z_t \mid \phi_t \sim \mathcal{VM}(\phi_t, \kappa_z \delta t)$, where $\phi_t$ is the head direction and $\kappa_z$ is the observation precision. As a function of $\phi_t$, its likelihood is the density of $\mathcal{VM}(z_t, \kappa_z \delta t)$.

**Lemma.** A direction observation adds the vector $\kappa_z\, \delta t\, (\cos z_t, \sin z_t)$ to the belief vector: this is exact Bayes, since the product of von Mises densities $\mathcal{VM}(\mu, \kappa)\,\mathcal{VM}(z, \kappa_z\delta t)$ is von Mises with parameter vector equal to the sum $\kappa(\cos\mu, \sin\mu) + \kappa_z\delta t\,(\cos z, \sin z)$, after normalisation.

## Sources

- A. Kutschireiter, M. A. Basnak, R. I. Wilson, J. Drugowitsch, "Bayesian inference in ring attractor networks", Proceedings of the National Academy of Sciences of the USA 120 (2023) e2210622120, Methods, paragraph on the natural parameters of the von Mises distribution (derivation in SI Appendix), <https://doi.org/10.1073/pnas.2210622120> (PMC9992764).
