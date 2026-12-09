# Anisotropic Fourier law of heat conduction and positive entropy production

In an anisotropic rigid continuum with thermal conductivity tensor $\mathbf{K}$, Fourier's constitutive law $\mathbf{q} = -\mathbf{K}\nabla T$ yields local thermal entropy production $\sigma_s = T^{-2}(\nabla T)^\mathsf{T}\mathbf{K}\nabla T$, which is nonnegative for all gradients iff the symmetric part of $\mathbf{K}$ is positive semidefinite.

Let $\Omega \subseteq \mathbb{R}^3$ be an open rigid solid with positive density $\rho(\mathbf{x}) > 0$, positive specific heat capacity $c_v(\mathbf{x}) > 0$, positive temperature field $T(\mathbf{x}, t) > 0$, volumetric heat source $\dot q(\mathbf{x}, t)$, and $3\times 3$ real **thermal conductivity tensor** $\mathbf{K}(\mathbf{x})$. For each time, temperature and heat flux are differentiable in space on $\Omega$; for each point of $\Omega$, temperature is differentiable in time.

**1. Anisotropic Fourier constitutive law.** The local heat-flux vector $\mathbf{q}(\mathbf{x}, t) \in \mathbb{R}^3$ is linearly related to the temperature gradient by

$$
\mathbf{q} = -\mathbf{K}\,\nabla T.
$$

**2. Continuum energy balance (anisotropic heat equation).** Combining local energy conservation $\rho c_v \partial_t T + \nabla\cdot\mathbf{q} = \dot q$ with Fourier's law produces the conduction equation

$$
\rho c_v \frac{\partial T}{\partial t} = \nabla\cdot(\mathbf{K}\nabla T) + \dot q.
$$

**3. Local thermal entropy production.** With entropy flux $\mathbf{J}_s = \mathbf{q}/T$ and heat-source entropy supply $\dot q / T$, the local entropy-production rate due to conduction is

$$
\sigma_s = \mathbf{q}\cdot\nabla\!\left(\frac{1}{T}\right) = -\frac{\mathbf{q}\cdot\nabla T}{T^2} = \frac{1}{T^2}(\nabla T)^\mathsf{T}\mathbf{K}\,\nabla T.
$$

Hence $\sigma_s \ge 0$ holds for every temperature gradient $\nabla T \in \mathbb{R}^3$ if and only if the symmetric part $\frac{1}{2}(\mathbf{K} + \mathbf{K}^\mathsf{T})$ is positive semidefinite (in an isotropic medium $\mathbf{K} = k I_3$, this reduces to $k \ge 0$).

## Context

Generalizes one-dimensional scalar thermal-resistance conduction to three-dimensional anisotropic crystals and connects Fourier's law directly to the local second law of irreversible thermodynamics.

## Expansion

Use $\nabla(1/T) = -T^{-2}\nabla T$ and $v^\mathsf{T}Kv = v^\mathsf{T}K_s v$ (where $\mathbf{K}_s = \frac{1}{2}(\mathbf{K}+\mathbf{K}^\mathsf{T})$) for every $\mathbf{v} \in \mathbb{R}^3$ (since the antisymmetric part has zero quadratic form). Thus $\sigma_s \ge 0$ for all $\nabla T$ iff $\mathbf{K}_{\mathrm{sym}} \succeq 0$.

## Sources

- J. Fourier, *Théorie analytique de la chaleur* (Firmin Didot, Paris, 1822); English translation by A. Freeman (Cambridge University Press, 1878).
- S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics* (North-Holland, 1962; Dover, 1984), Chapter IV, Section 2.
- L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987), Section 49, [ScienceDirect](https://doi.org/10.1016/C2013-0-03799-1).
