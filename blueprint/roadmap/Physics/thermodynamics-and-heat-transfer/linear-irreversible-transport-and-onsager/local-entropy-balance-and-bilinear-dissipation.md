# Local entropy balance and bilinear entropy production in multicomponent continua

Under local thermodynamic equilibrium $T\,ds = du + P\,dv - \sum_\alpha \mu_\alpha\,dc_\alpha$ coupled to continuum mass, momentum and energy balances, total entropy flux $\rho s\mathbf{u} + \mathbf{J}_s$ satisfies the local balance with source $\sigma_s$ and bilinear entropy production $\sigma_s = \sum_i \mathbf{J}_i\cdot\mathbf{X}_i$.

**Theorem.** Consider a smooth non-reacting $K$-component continuum fluid with total density $\rho > 0$, barycentric velocity $\mathbf{u}$, mass fractions $c_\alpha$ ($\sum_{\alpha=1}^K c_\alpha = 1$), diffusive mass fluxes $\mathbf{J}_\alpha$ ($\sum_{\alpha=1}^K \mathbf{J}_\alpha = \mathbf{0}$), heat flux $\mathbf{J}_q$, viscous stress tensor $\boldsymbol{\Pi}$, specific internal energy $u$, specific volume $v = 1/\rho$, positive temperature $T > 0$, pressure $P$, and specific chemical potentials $\mu_\alpha$. Assume the continuum balance laws (zero external body forces):

$$
\rho\frac{Dc_\alpha}{Dt} = -\nabla\cdot\mathbf{J}_\alpha, \qquad \rho\frac{Du}{Dt} = -\nabla\cdot\mathbf{J}_q - P(\nabla\cdot\mathbf{u}) + \boldsymbol{\Pi}:\nabla\mathbf{u},
$$

together with the **local thermodynamic equilibrium** Gibbs relation along fluid trajectories:

$$
T\frac{Ds}{Dt} = \frac{Du}{Dt} + P\frac{Dv}{Dt} - \sum_{\alpha=1}^K \mu_\alpha\frac{Dc_\alpha}{Dt},
$$

where $\rho\frac{Dv}{Dt} = \nabla\cdot\mathbf{u}$ from mass conservation.

Then the entropy density $\rho s$ satisfies the **local entropy balance equation**

$$
\frac{\partial(\rho s)}{\partial t} + \nabla\cdot\left(\rho s\,\mathbf{u} + \mathbf{J}_s\right) = \sigma_s,
$$

with diffusive entropy flux $\mathbf{J}_s$ and **bilinear entropy-production rate** $\sigma_s$ given explicitly by

$$
\mathbf{J}_s = \frac{1}{T}\left(\mathbf{J}_q - \sum_{\alpha=1}^K \mu_\alpha\mathbf{J}_\alpha\right),
$$

$$
\sigma_s = \mathbf{J}_q\cdot\nabla\!\left(\frac{1}{T}\right) - \sum_{\alpha=1}^K \mathbf{J}_\alpha\cdot\nabla\!\left(\frac{\mu_\alpha}{T}\right) + \frac{1}{T}\boldsymbol{\Pi}:\nabla\mathbf{u}.
$$

Thus every irreversible transport process contributes a conjugate flux–force product $\mathbf{J}_i\cdot\mathbf{X}_i$ to $\sigma_s$, identifying the canonical thermodynamic forces $\mathbf{X}_q = \nabla(1/T)$ and $\mathbf{X}_\alpha = -\nabla(\mu_\alpha/T)$.

## Context

Central structural theorem of linear irreversible thermodynamics (de Groot–Mazur): identifies the exact conjugate force–flux pairs required to formulate Fick–Fourier coupling and Onsager reciprocity.

## Depends on

- [First law along a differentiable curve of states](../../../Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/first-law.md)
- [Fick's first law](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/fick-flux.md)
- [Fick's second law from the continuity equation](../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/fick-continuity-imply-diffusion.md)

## Proof depends on

- [First law along a differentiable curve of states](../../../Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/first-law.md)

## Expansion

Multiply the local Gibbs relation by $\rho/T$, substitute $\rho Du/Dt$, $\rho Dv/Dt = \nabla\cdot\mathbf{u}$ (canceling the reversible pressure-work term $P\nabla\cdot\mathbf{u}$ identically), and $\rho Dc_\alpha/Dt = -\nabla\cdot\mathbf{J}_\alpha$. Apply the divergence product rule to $-T^{-1}\nabla\cdot\mathbf{J}_q$ and $(\mu_\alpha/T)\nabla\cdot\mathbf{J}_\alpha$ to separate $\nabla\cdot\mathbf{J}_s$ from $\sigma_s$, and rewrite $\rho Ds/Dt = \partial_t(\rho s) + \nabla\cdot(\rho s\mathbf{u})$ via continuity.

## Sources

- S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics* (North-Holland, 1962; Dover, 1984), Chapter III, Sections 2–3, Eqs. (15)–(23).
- I. Prigogine, *Introduction to Thermodynamics of Irreversible Processes*, 3rd ed. (Interscience, 1967), Chapter III.
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 14, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
