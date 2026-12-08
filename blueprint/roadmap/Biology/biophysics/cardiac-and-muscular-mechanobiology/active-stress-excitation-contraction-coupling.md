# Active-stress excitation–contraction coupling in continuum muscle mechanics

The active-stress formulation models electromechanical contraction in cardiac and skeletal muscle by adding a fiber-directed active Piola–Kirchhoff stress driven by intracellular calcium concentration, fiber stretch, and shortening rate to the passive hyperelastic stress.

**Definition.** Let $\mathbf{F} \in \mathbb{M}^3_+$ ($\det\mathbf{F} = J > 0$) be the deformation gradient of a fibrous muscular continuum with unit reference fiber field $\mathbf{f}_0$ ($|\mathbf{f}_0| = 1$), deformed fiber vector $\mathbf{F}\mathbf{f}_0$, fiber stretch $\lambda_f = |\mathbf{F}\mathbf{f}_0| > 0$, and deformed unit fiber direction $\mathbf{f} = \mathbf{F}\mathbf{f}_0 / \lambda_f$. Let $\Psi_{\mathrm{pas}}(\mathbf{F})$ be a differentiable passive hyperelastic strain energy (with passive first Piola–Kirchhoff stress $\mathbf{P}_{\mathrm{pas}} = \partial_{\mathbf{F}}\Psi_{\mathrm{pas}} - p J \mathbf{F}^{-\mathsf{T}}$ in the incompressible case $J = 1$).

Given a nonnegative scalar **active fiber tension** $T_a = \hat T_a(c, \lambda_f, \dot\lambda_f) \ge 0$ depending on intracellular calcium concentration $c(x, t) \ge 0$ (coupled to cellular electrophysiology), local sarcomere stretch $\lambda_f$, and stretch rate $\dot\lambda_f$, the **active-stress continuum decomposition** defines the total first Piola–Kirchhoff stress $\mathbf{P}$ and Cauchy stress $\boldsymbol{\sigma} = J^{-1} \mathbf{P}\mathbf{F}^{\mathsf{T}}$ by

$$
\mathbf{P} = \mathbf{P}_{\mathrm{pas}}(\mathbf{F}) + \mathbf{P}_{\mathrm{act}}(\mathbf{F}, T_a), \qquad \mathbf{P}_{\mathrm{act}}(\mathbf{F}, T_a) = T_a\, \frac{\mathbf{F}\mathbf{f}_0 \otimes \mathbf{f}_0}{\lambda_f},
$$

$$
\boldsymbol{\sigma} = \boldsymbol{\sigma}_{\mathrm{pas}}(\mathbf{F}) + \frac{\lambda_f}{J}\, T_a\, \mathbf{f} \otimes \mathbf{f}.
$$

Because $\lambda_f = |\mathbf{F}\mathbf{f}_0| > 0$ for every $\mathbf{F} \in \mathbb{M}^3_+$ and $J > 0$, both denominators are strictly positive. (This additive stress formulation contrasts with the multiplicative active-strain split $\mathbf{F} = \mathbf{F}_e \mathbf{F}_a$.)

## Depends on

- [Hyperelastic material](../../physiology/muscle/mathematical-biomechanics/fibre-reinforced-hyperelasticity/hyperelastic-material.md)
- [Generalized Hill model of active contraction](../../physiology/muscle/mathematical-biomechanics/active-contraction/generalized-hill-model-of-active-contraction.md)
- [Orthotropic active strain with sheetlet thickening](../../physiology/muscle/mathematical-biomechanics/active-contraction/orthotropic-active-strain-with-sheetlet-thickening.md)
- [Active length–tension relation of a sarcomere](../../physiology/muscle/sarcomere-length-tension-relation.md)

## Proof depends on

None.

## Sources

- M. P. Nash and A. V. Panfilov, "Electromechanical model of excitable tissue to study reentrant cardiac arrhythmias", *Progress in Biophysics and Molecular Biology* 85 (2004), 501–522, Section 2.2, [doi:10.1016/j.pbiomolbio.2004.01.016](https://doi.org/10.1016/j.pbiomolbio.2004.01.016).
- D. Ambrosi and S. Pezzuto, "Active stress vs. active strain in mechanobiology: constitutive issues", *Journal of Elasticity* 107 (2012), 199–212, Section 2, [doi:10.1007/s10659-011-9351-4](https://doi.org/10.1007/s10659-011-9351-4).
- A. Quarteroni, T. Lassila, S. Rossi, and R. Ruiz-Baier, "Integrated heart—coupling multiscale and multiphysics models for the simulation of the cardiac function", *Computer Methods in Applied Mechanics and Engineering* 314 (2017), 345–407, Section 3.3, [doi:10.1016/j.cma.2016.05.031](https://doi.org/10.1016/j.cma.2016.05.031).
