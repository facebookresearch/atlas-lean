# Welfare responds as if the network were fixed

In the [technique choice under uncertainty and equilibrium](technique-choice-under-uncertainty-and-equilibrium.md), let $W(\mu, \Sigma) = \max_{\alpha \in \mathcal A}W(\alpha, \mu, \Sigma)$, with $W(\alpha, \mu, \Sigma)$ as in [efficient networks maximize mean-variance welfare](efficient-networks-maximize-mean-variance-welfare.md). Extend $W(\alpha, \mu, \Sigma)$ to all $\Sigma \in \mathbb{R}^{n\times n}$ by the same formula. Fix $(\mu, \Sigma)$, and suppose that for all $(\mu', \Sigma')$ in a neighborhood the maximizer $\alpha^*(\mu', \Sigma')$ is unique. Write $\omega = \omega(\alpha^*(\mu, \Sigma))$, and treat the entries $\Sigma_{ij}$ as independent coordinates.

**Theorem.**

1. $W$ is differentiable at $(\mu, \Sigma)$, with

    $$\frac{\partial W}{\partial\mu_i} = \omega_i, \qquad \frac{\partial W}{\partial\Sigma_{ij}} = -\tfrac12(\rho - 1)\,\omega_i\omega_j.$$

    These equal the derivatives of $W(\alpha, \mu, \Sigma)$ with the network held fixed at $\alpha = \alpha^*(\mu, \Sigma)$.

2. At $\Sigma = 0$, the moments of GDP at the efficient network, $E^*(\mu, \Sigma) = E[y(\alpha^*)]$ and $V^*(\mu, \Sigma) = V[y(\alpha^*)]$, satisfy $\partial E^*/\partial\mu_i = \omega_i$ and $\partial V^*/\partial\Sigma_{ij} = \omega_i\omega_j$.

**Proof.**

1. For fixed $\alpha$,

    $$W(\alpha, \mu, \Sigma) = \omega(\alpha)^{\top}(\mu + a(\alpha)) - \frac12(\rho - 1)\omega(\alpha)^{\top}\Sigma\,\omega(\alpha)$$

    is affine in $(\mu, \Sigma)$. Its gradient there is

    $$(\omega(\alpha), -\frac12(\rho - 1)\omega(\alpha)\omega(\alpha)^{\top}),$$

    which is continuous in $\alpha$ on the compact set $\mathcal A$. By Danskin's theorem, the value function of a maximum of such functions has directional derivatives given by the maximum of these gradients over the maximizers. With a unique maximizer this is a linear map, and by the maximum theorem the maximizer depends continuously on the parameters, so $W$ is differentiable with the stated partial derivatives.

2. When $\Sigma = 0$, $W(\mu', 0) = E^*(\mu', 0)$, so $\partial E^*/\partial\mu_i = \omega_i$ by part 1. For $V^*$, let $\omega(t) = \omega(\alpha^*(\mu, tE_{ij}))$, where $E_{ij}$ is the coordinate perturbation. Then

    $$V^*(\mu, tE_{ij})/t = \omega(t)^{\top}E_{ij}\,\omega(t) \to \omega_i\omega_j$$

    as $t \to 0$, by continuity of the maximizer. And $V^*(\mu, 0) = 0$. ∎

## Depends on

- [Efficient networks maximize mean-variance welfare](efficient-networks-maximize-mean-variance-welfare.md)
- [Technique choice under uncertainty and equilibrium](technique-choice-under-uncertainty-and-equilibrium.md)

## Proof depends on

- [Efficient networks maximize mean-variance welfare](efficient-networks-maximize-mean-variance-welfare.md)

## Sources

- A. Kopytov, B. Mishra, K. Nimark and M. Taschereau-Dumouchel, "Endogenous production networks under supply chain uncertainty", *Econometrica* 92(5):1621–1659, 2024, <https://doi.org/10.3982/ECTA20629>: Proposition 5 and Corollaries 4 and 6, with proofs in Appendix A of the Supplementary Material, pages 11–12 and 14.
