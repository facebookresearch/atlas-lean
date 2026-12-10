# Active nematic stress and incompressible active nematodynamics

An active nematic fluid extends passive Ericksen–Leslie nematodynamics by adding a nonequilibrium force-dipole active stress $\boldsymbol{\sigma}^{\mathrm{act}} = -\zeta \mathbf{Q}$ proportional to the nematic order tensor, distinguishing extensile ($\zeta > 0$) and contractile ($\zeta < 0$) active suspensions.

**Definition.** Consider an incompressible active suspension in $\mathbb{R}^d$ ($d \in \{2, 3\}$) described by a divergence-free velocity field $\mathbf{v}$ ($\nabla\cdot\mathbf{v} = 0$), pressure $p$, and nematic order tensor $\mathbf{Q} \in \mathcal{S}_0^d$ (or unit director $\mathbf{n} \in S^{d-1}$ with $\mathbf{Q} = \mathbf{n}\otimes\mathbf{n} - \frac{1}{d}\mathbf{I}$). Fix an **activity coefficient** $\zeta \in \mathbb{R}$, shear viscosity $\eta > 0$, rotational viscosity $\gamma_1 > 0$, and flow-alignment parameter $\lambda = -\gamma_2/\gamma_1 \in \mathbb{R}$.

The **active nematic stress tensor** is the symmetric traceless force-dipole contribution

$$
\boldsymbol{\sigma}^{\mathrm{act}} = -\zeta \mathbf{Q},
$$

where $\zeta > 0$ denotes **extensile** active units (pushers exerting outward dipolar forces along $\mathbf{n}$) and $\zeta < 0$ denotes **contractile** active units (pullers pulling inward along $\mathbf{n}$). In the overdamped Stokes regime, the **incompressible active nematodynamic equations** combine the Ericksen elastic stress $\boldsymbol{\sigma}^{\mathrm{E}}$, the Leslie viscous stress $\boldsymbol{\sigma}^{\mathrm{L}}$ (in the isotropic-viscosity reduction, $2\eta\mathbf{D} - \frac{\lambda}{2}(\mathbf{n}\otimes\mathbf{h} + \mathbf{h}\otimes\mathbf{n}) + \frac{1}{2}(\mathbf{n}\otimes\mathbf{h} - \mathbf{h}\otimes\mathbf{n})$), and the active stress $\boldsymbol{\sigma}^{\mathrm{act}}$:

$$
-\nabla p + \nabla\cdot\bigl(\boldsymbol{\sigma}^{\mathrm{L}} + \boldsymbol{\sigma}^{\mathrm{E}} + \boldsymbol{\sigma}^{\mathrm{act}}\bigr) = \mathbf{0}, \qquad \nabla\cdot\mathbf{v} = 0,
$$

coupled to the flow-aligning director evolution equation

$$
\partial_t \mathbf{n} + (\mathbf{v}\cdot\nabla)\mathbf{n} + \boldsymbol{\Omega}\mathbf{n} = \lambda\bigl(\mathbf{D}\mathbf{n} - (\mathbf{n}\cdot\mathbf{D}\mathbf{n})\mathbf{n}\bigr) + \frac{1}{\gamma_1}\bigl(\mathbf{h} - (\mathbf{h}\cdot\mathbf{n})\mathbf{n}\bigr).
$$

## Depends on

- [Ericksen–Leslie incompressible nematodynamic equations](ericksen-leslie-nematodynamic-equations.md)
- [Landau–de Gennes Q-tensor free energy for nematic liquid crystals](landau-de-gennes-q-tensor-free-energy.md)

## Proof depends on

None.

## Sources

- R. A. Simha and S. Ramaswamy, "Hydrodynamic fluctuations and instabilities in ordered suspensions of self-propelled particles", *Physical Review Letters* 89 (2002), 058101, Eqs. (1)–(3), [doi:10.1103/PhysRevLett.89.058101](https://doi.org/10.1103/PhysRevLett.89.058101).
- M. C. Marchetti, J. F. Joanny, S. Ramaswamy, T. B. Liverpool, J. Prost, M. Rao, and R. A. Simha, "Hydrodynamics of soft active matter", *Reviews of Modern Physics* 85 (2013), 1143–1189, Section IV.A, [doi:10.1103/RevModPhys.85.1143](https://doi.org/10.1103/RevModPhys.85.1143).
