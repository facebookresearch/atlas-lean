# Kirkwood-Frohlich Dielectric Equation

For a classical fluid of rigid nonpolarizable dipoles, the static dielectric constant is determined exactly by the density, the dipole moment, the temperature and the Kirkwood correlation factor $g_K$ through $\frac{(\varepsilon-1)(2\varepsilon+1)}{9\varepsilon}=\frac{4\pi\rho\mu^2}{9kT}g_K$.

Work in Gaussian units. Consider an isotropic classical fluid in equilibrium at temperature $T>0$, of number density $\rho>0$, whose molecules carry rigid permanent point dipoles $\boldsymbol{\mu}_i$ of fixed length $\mu>0$ and no polarizability. Let a sphere $S$ of macroscopic volume $V$ containing $N=\rho V$ molecules be embedded in an infinite continuum of the same static dielectric constant $\varepsilon\geq 1$, and let $\mathbf{M}=\sum_{i\in S}\boldsymbol{\mu}_i$ be its total moment. Define the Kirkwood factor by $g_K=\langle\mathbf{M}\cdot\boldsymbol{\mu}_1\rangle_0/\mu^2$, the average taken in zero applied field, for a molecule well inside $S$. Assume linear response of the sphere to a weak uniform applied field and that $V$ is large enough that the average is independent of the molecule chosen. Then

$$
\frac{(\varepsilon-1)(2\varepsilon+1)}{9\varepsilon}=\frac{4\pi\rho\mu^2}{9kT}\,g_K.
$$

Equivalently, with $\langle\mathbf{M}^2\rangle_0=N\mu^2g_K$, the sphere-in-own-medium fluctuation formula reads $\frac{(\varepsilon-1)(2\varepsilon+1)}{3\varepsilon}=\frac{4\pi\langle\mathbf{M}^2\rangle_0}{3VkT}$. For $g_K=1$ and $\varepsilon-1\to 0$ this reduces to the dilute Debye law $\varepsilon-1=\frac{4\pi\rho\mu^2}{3kT}$.

## Context

The Kirkwood-Frohlich equation is the exact statistical-mechanical link between the dielectric constant of a polar liquid and its orientational correlations, and it is used to extract dipole correlations from simulations and measurements on water and other polar solvents.

## Depends on

None.

## Proof depends on

None.

## Expansion

One computes, by linear response, the mean moment of the sphere induced by a weak field applied at infinity: the field inside a sphere embedded in its own medium equals the macroscopic field, so the macroscopic polarization $(\varepsilon-1)\mathbf{E}/(4\pi)$ is related to the field acting on the sphere's dipoles, which differs from the Maxwell field by the reaction of the surrounding continuum. The reaction-field boundary value problem gives the general relation $\frac{(\varepsilon-1)(2\varepsilon'+1)}{2\varepsilon'+\varepsilon}=\frac{4\pi\langle\mathbf{M}^2\rangle}{3VkT}$ for a surrounding medium $\varepsilon'$, and setting $\varepsilon'=\varepsilon$ yields the stated identity. Writing $\langle\mathbf{M}^2\rangle_0=\sum_i\langle\boldsymbol{\mu}_i\cdot\mathbf{M}\rangle_0=N\mu^2g_K$ converts it to Kirkwood's form. Prerequisites are classical linear response (fluctuation-dissipation) for the canonical ensemble, the transmission problem for a dielectric sphere in a dielectric medium, and the macroscopic limit $V\to\infty$ with shape-dependent boundary terms controlled.

## Sources

- J. G. Kirkwood, The dielectric polarization of polar liquids, J. Chem. Phys. 7 (1939) 911-919. [doi:10.1063/1.1750343](https://doi.org/10.1063/1.1750343)
