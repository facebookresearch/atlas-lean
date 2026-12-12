# Ericksen–Leslie incompressible nematodynamic equations

The Ericksen–Leslie equations couple incompressible viscous fluid flow $\mathbf{v}$ with a unit nematic director field $\mathbf{n}$ through the elastic Ericksen stress, anisotropic Leslie viscous stress, molecular field $\mathbf{h} = -\delta \mathcal{F}_{\mathrm{FO}}/\delta \mathbf{n}$, and projected flow-alignment director transport.

**Definition.** On an open fluid domain $\Omega \subset \mathbb{R}^3$ with constant density $\rho > 0$ (or in the Stokes limit $\rho = 0$), let $\mathbf{v}(x, t)$ be a divergence-free velocity field ($\nabla\cdot\mathbf{v} = 0$), $p(x, t)$ the hydrostatic pressure, and $\mathbf{n}(x, t) \in S^2$ a unit director field. Define the symmetric rate-of-strain tensor $D_{ij} = \frac{1}{2}(\partial_i v_j + \partial_j v_i)$, the vorticity tensor $\Omega_{ij} = \frac{1}{2}(\partial_i v_j - \partial_j v_i)$, the corotational director rate $\mathbf{N} = \partial_t \mathbf{n} + (\mathbf{v}\cdot\nabla)\mathbf{n} + \boldsymbol{\Omega}\mathbf{n}$ (which satisfies $\mathbf{N}\cdot\mathbf{n} = 0$), and the **molecular field** $\mathbf{h} = -\frac{\delta \mathcal{F}_{\mathrm{FO}}}{\delta \mathbf{n}}$.

Fix Leslie viscosity coefficients $\alpha_1, \dots, \alpha_6 \in \mathbb{R}$ satisfying Parodi's Onsager symmetry relation $\alpha_2 + \alpha_3 = \alpha_6 - \alpha_5$, with rotational viscosity $\gamma_1 = \alpha_3 - \alpha_2 > 0$ and torsion coefficient $\gamma_2 = \alpha_6 - \alpha_5 = \alpha_2 + \alpha_3$ (defining the flow-alignment parameter $\lambda = -\gamma_2/\gamma_1$). The **incompressible Ericksen–Leslie equations** are

$$
\rho\bigl(\partial_t \mathbf{v} + (\mathbf{v}\cdot\nabla)\mathbf{v}\bigr) = -\nabla p + \nabla\cdot\bigl(\boldsymbol{\sigma}^{\mathrm{E}} + \boldsymbol{\sigma}^{\mathrm{L}}\bigr), \qquad \nabla\cdot\mathbf{v} = 0,
$$

$$
\gamma_1 \mathbf{N} + \gamma_2\bigl(\mathbf{D}\mathbf{n} - (\mathbf{n}\cdot\mathbf{D}\mathbf{n})\mathbf{n}\bigr) = \mathbf{h} - (\mathbf{h}\cdot\mathbf{n})\mathbf{n},
$$

where the **Ericksen elastic stress** is $\sigma^{\mathrm{E}}_{ij} = -\frac{\partial f_{\mathrm{FO}}}{\partial (\partial_j n_k)} \partial_i n_k$ and the **Leslie viscous stress** is

$$
\sigma^{\mathrm{L}}_{ij} = \alpha_1 n_i n_j n_k n_l D_{kl} + \alpha_2 n_j N_i + \alpha_3 n_i N_j + \alpha_4 D_{ij} + \alpha_5 n_j n_k D_{ki} + \alpha_6 n_i n_k D_{kj}.
$$

## Depends on

- [Frank–Oseen elastic free energy of a nematic liquid crystal](frank-oseen-nematic-elastic-free-energy.md)
- [Mean pressure of a tension-positive stress tensor](../../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/body-fixed-and-inertial-frames/mean-pressure.md)

## Proof depends on

None.

## Sources

- F. M. Leslie, "Some constitutive equations for liquid crystals", *Archive for Rational Mechanics and Analysis* 28 (1968), 265–283, Section 3, [doi:10.1007/BF00251810](https://doi.org/10.1007/BF00251810).
- J. L. Ericksen, "Conservation laws for liquid crystals", *Transactions of the Society of Rheology* 5 (1961), 23–34, [doi:10.1122/1.548883](https://doi.org/10.1122/1.548883).
- P.-G. de Gennes and J. Prost, *The Physics of Liquid Crystals*, 2nd ed. (Oxford University Press, 1993), Chapter 5, Section 5.1, [ISBN 978-0-19-851785-6](https://global.oup.com/academic/product/the-physics-of-liquid-crystals-9780198517856).
