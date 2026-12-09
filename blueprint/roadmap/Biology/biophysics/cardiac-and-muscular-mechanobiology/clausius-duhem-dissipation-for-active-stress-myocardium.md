# Mechanical power balance and Clausius–Duhem dissipation for active-stress myocardium

For an incompressible hyperelastic solid augmented with fiber-directed active stress $\mathbf{P}_{\mathrm{act}} = T_a \lambda_f^{-1} \mathbf{F}\mathbf{f}_0 \otimes \mathbf{f}_0$, the excess of stress power over passive free-energy rate equals $T_a \dot\lambda_f$, proving that active shortening requires positive chemical ATP power input to satisfy the second law of thermodynamics.

**Theorem (Ambrosi–Pezzuto).** Let $\mathbf{F}(t) \in \mathrm{SL}_3(\mathbb{R})$ be a $C^1$ isochoric deformation trajectory ($\det\mathbf{F}(t) \equiv 1$, hence $\mathbf{F}^{-\mathsf{T}} : \dot{\mathbf{F}} = \operatorname{tr}(\dot{\mathbf{F}}\mathbf{F}^{-1}) = 0$) with fiber direction $\mathbf{f}_0$ ($|\mathbf{f}_0| = 1$) and fiber stretch $\lambda_f(t) = |\mathbf{F}(t)\mathbf{f}_0| > 0$. Let $\Psi_{\mathrm{pas}}(\mathbf{F})$ be $C^1$ and let the total first Piola–Kirchhoff stress be $\mathbf{P} = \partial_{\mathbf{F}}\Psi_{\mathrm{pas}}(\mathbf{F}) - p\mathbf{F}^{-\mathsf{T}} + T_a \lambda_f^{-1} \mathbf{F}\mathbf{f}_0 \otimes \mathbf{f}_0$.

**1. (Exact stress-power identity.)** Differentiating $\lambda_f^2 = (\mathbf{F}\mathbf{f}_0)\cdot(\mathbf{F}\mathbf{f}_0)$ gives $\dot\lambda_f = \lambda_f^{-1}(\mathbf{F}\mathbf{f}_0 \otimes \mathbf{f}_0) : \dot{\mathbf{F}}$, and therefore

$$
\mathbf{P} : \dot{\mathbf{F}} - \frac{d}{dt}\Psi_{\mathrm{pas}}\bigl(\mathbf{F}(t)\bigr) = T_a\, \dot\lambda_f.
$$

**2. (Isothermal Clausius–Duhem requirement.)** Including an external biochemical power supply $\mathcal{P}_{\mathrm{chem}}$ per unit reference volume (from ATP hydrolysis), the isothermal Clausius–Duhem dissipation inequality $\mathcal{D} = \mathbf{P}:\dot{\mathbf{F}} + \mathcal{P}_{\mathrm{chem}} - \dot\Psi_{\mathrm{pas}} \ge 0$ reduces to

$$
\mathcal{D} = \mathcal{P}_{\mathrm{chem}} + T_a \dot\lambda_f \ge 0 \qquad \Longleftrightarrow \qquad \mathcal{P}_{\mathrm{chem}} \ge -T_a \dot\lambda_f.
$$

In particular, during concentric active shortening ($T_a > 0$ and $\dot\lambda_f < 0$), passive thermodynamics ($\mathcal{P}_{\mathrm{chem}} = 0$) is violated and strictly positive biochemical power $\mathcal{P}_{\mathrm{chem}} \ge -T_a \dot\lambda_f > 0$ is required.

## Depends on

- [Active-stress excitation–contraction coupling in continuum muscle mechanics](active-stress-excitation-contraction-coupling.md)
- [Continuum active mechanical power density under Hill force–velocity coupling](hill-force-velocity-continuum-active-stress-power.md)

## Proof depends on

- [Active-stress excitation–contraction coupling in continuum muscle mechanics](active-stress-excitation-contraction-coupling.md)
- [Continuum active mechanical power density under Hill force–velocity coupling](hill-force-velocity-continuum-active-stress-power.md)

## Sources

- D. Ambrosi and S. Pezzuto, "Active stress vs. active strain in mechanobiology: constitutive issues", *Journal of Elasticity* 107 (2012), 199–212, Section 3, [doi:10.1007/s10659-011-9351-4](https://doi.org/10.1007/s10659-011-9351-4).
- S. Rossi, T. Lassila, R. Ruiz-Baier, A. Sequeira, and A. Quarteroni, "Thermodynamically consistent orthotropic activation model capturing ventricular systolic wall thickening in cardiac electromechanics", *European Journal of Mechanics A/Solids* 48 (2014), 129–142, Section 2.1, [doi:10.1016/j.euromechsol.2013.10.009](https://doi.org/10.1016/j.euromechsol.2013.10.009).
