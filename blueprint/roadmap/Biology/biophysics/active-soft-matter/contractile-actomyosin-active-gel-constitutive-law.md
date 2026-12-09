# Contractile actomyosin active-gel constitutive equations

Active gel theory models the actomyosin cytoskeleton as a viscoelastic polar or nematic continuum driven out of equilibrium by ATP hydrolysis chemical potential $\Delta\mu$, deriving linear constitutive couplings for stress, polarization rate, and ATP consumption rate from irreversible thermodynamics.

**Definition.** Consider an incompressible active polar viscoelastic gel in $\mathbb{R}^d$ ($d \in \{2, 3\}$) with velocity field $\mathbf{v}$ ($\nabla\cdot\mathbf{v} = 0$), hydrostatic pressure $P$, symmetric strain-rate tensor $\mathbf{u} = \frac{1}{2}(\nabla\mathbf{v} + (\nabla\mathbf{v})^{\mathsf{T}})$, vorticity $\boldsymbol{\omega} = \frac{1}{2}(\nabla\mathbf{v} - (\nabla\mathbf{v})^{\mathsf{T}})$, unit polarization field $\mathbf{p}$ ($|\mathbf{p}| = 1$), molecular field $\mathbf{h} = -\delta \mathcal{F}/\delta\mathbf{p}$, and ATP hydrolysis chemical-potential difference $\Delta\mu = \mu_{\mathrm{ATP}} - \mu_{\mathrm{ADP}} - \mu_{\mathrm{P_i}} \in \mathbb{R}$.

Fix shear viscosity $\eta > 0$, Maxwell viscoelastic relaxation time $\tau \ge 0$, rotational viscosity $\gamma_1 > 0$, flow-coupling coefficient $\nu_1 \in \mathbb{R}$, active-polarization coupling constant $\lambda_1 \in \mathbb{R}$, and active stress coefficient $\zeta \in \mathbb{R}$ (consistent with $\boldsymbol{\sigma}^{\mathrm{act}} = -\zeta\Delta\mu(\mathbf{p}\otimes\mathbf{p} - \frac{1}{d}\mathbf{I})$, so $\zeta\Delta\mu < 0$ is contractile for actomyosin networks and $\zeta\Delta\mu > 0$ is extensile). Writing $\frac{D}{Dt}$ for the **corotational (Jaumann) material derivative** ($\frac{D\mathbf{p}}{Dt} = \partial_t \mathbf{p} + (\mathbf{v}\cdot\nabla)\mathbf{p} + \boldsymbol{\omega}\mathbf{p}$), the **Kruse–Joanny–Jülicher–Prost–Sekimoto active-gel constitutive equations** for the symmetric non-pressure stress $\boldsymbol{\sigma}^{\mathrm{s}}$ and polarization rate are

$$
\left(1 + \tau \frac{D}{Dt}\right) \sigma^{\mathrm{s}}_{ij} = 2\eta u_{ij} + \frac{\nu_1}{2}\bigl(p_i h_j + p_j h_i\bigr) - \zeta \Delta\mu \left(p_i p_j - \frac{1}{d}\delta_{ij}\right),
$$

$$
\frac{D p_i}{Dt} = \frac{1}{\gamma_1} h_i - \nu_1 u_{ij} p_j + \lambda_1 \Delta\mu\, p_i,
$$

with total stress $\sigma_{ij} = -P\,\delta_{ij} + \sigma^{\mathrm{s}}_{ij} + \frac{1}{2}(p_i h_j - p_j h_i) + \sigma^{\mathrm{E}}_{ij}$, where the antisymmetric part enforces angular-momentum balance and the reactive $\nu_1$ couplings satisfy Onsager reciprocity.

## Depends on

- [Ericksen–Leslie incompressible nematodynamic equations](ericksen-leslie-nematodynamic-equations.md)
- [Active nematic stress and incompressible active nematodynamics](active-nematic-stress-and-hydrodynamic-equations.md)

## Proof depends on

None.

## Sources

- K. Kruse, J. F. Joanny, F. Jülicher, J. Prost, and K. Sekimoto, "Generic theory of active polar gels: a paradigm for cytoskeletal dynamics", *The European Physical Journal E* 16 (2005), 5–16, Section 2, Eqs. (7)–(12), [doi:10.1140/epje/e2005-00002-5](https://doi.org/10.1140/epje/e2005-00002-5).
- J. Prost, F. Jülicher, and J.-F. Joanny, "Active gel physics", *Nature Physics* 11 (2015), 111–117, [doi:10.1038/nphys3224](https://doi.org/10.1038/nphys3224).
