# Holzapfel–Ogden orthotropic strain-energy function for passive myocardium

The Holzapfel–Ogden (2009) constitutive law models passive ventricular myocardium as an incompressible orthotropic hyperelastic solid reinforced by mutually orthogonal myocyte fiber ($\mathbf{f}_0$), sheet ($\mathbf{s}_0$), and sheet-normal ($\mathbf{n}_0$) microstructural axes using exponential functions of four strain invariants.

**Definition.** Let $\mathbf{F} \in \mathrm{SL}_3(\mathbb{R})$ ($\det\mathbf{F} = 1$) with right Cauchy–Green tensor $\mathbf{C} = \mathbf{F}^{\mathsf{T}}\mathbf{F}$, and let $(\mathbf{f}_0, \mathbf{s}_0, \mathbf{n}_0)$ be a right-handed orthonormal reference triad representing the local myocardial fiber, sheet, and sheet-normal directions. Define the four invariants

$$
I_1 = \operatorname{tr}\mathbf{C}, \qquad I_{4f} = \mathbf{f}_0 \cdot \mathbf{C} \mathbf{f}_0, \qquad I_{4s} = \mathbf{s}_0 \cdot \mathbf{C} \mathbf{s}_0, \qquad I_{8fs} = \mathbf{f}_0 \cdot \mathbf{C} \mathbf{s}_0,
$$

and let $\langle x \rangle_+ = \max(x, 0)$ denote the tension-only Macaulay bracket. Fix eight strictly positive material constants $a, b, a_f, b_f, a_s, b_s, a_{fs}, b_{fs} > 0$. The **Holzapfel–Ogden incompressible orthotropic myocardial strain-energy density** is

$$
\Psi_{\mathrm{HO}}(\mathbf{C}) = \frac{a}{2b}\Bigl(\exp\bigl[b(I_1 - 3)\bigr] - 1\Bigr) + \sum_{i \in \{f, s\}} \frac{a_i}{2 b_i}\Bigl(\exp\bigl[b_i \langle I_{4i} - 1 \rangle_+^2\bigr] - 1\Bigr) + \frac{a_{fs}}{2 b_{fs}}\Bigl(\exp\bigl[b_{fs} I_{8fs}^2\bigr] - 1\Bigr).
$$

With $\mathbf{f} = \mathbf{F}\mathbf{f}_0$ and $\mathbf{s} = \mathbf{F}\mathbf{s}_0$, the incompressible Cauchy stress tensor is

$$
\boldsymbol{\sigma} = -p\mathbf{I} + 2\frac{\partial \Psi_{\mathrm{HO}}}{\partial I_1}\mathbf{B} + 2\frac{\partial \Psi_{\mathrm{HO}}}{\partial I_{4f}}\mathbf{f}\otimes\mathbf{f} + 2\frac{\partial \Psi_{\mathrm{HO}}}{\partial I_{4s}}\mathbf{s}\otimes\mathbf{s} + \frac{\partial \Psi_{\mathrm{HO}}}{\partial I_{8fs}}\bigl(\mathbf{f}\otimes\mathbf{s} + \mathbf{s}\otimes\mathbf{f}\bigr).
$$

## Depends on

- [Hyperelastic material](../../../physiology/muscle/mathematical-biomechanics/fibre-reinforced-hyperelasticity/hyperelastic-material.md)
- [Strain invariants of a fibre-reinforced solid](../../../physiology/muscle/mathematical-biomechanics/fibre-reinforced-hyperelasticity/strain-invariants-of-a-fibre-reinforced-solid.md)
- [Gasser–Ogden–Holzapfel dispersed-fibre strain energy](../../../physiology/muscle/mathematical-biomechanics/fibre-reinforced-hyperelasticity/gasser-ogden-holzapfel-dispersed-fibre-strain-energy.md)
- [Guccione strain energy](../../../physiology/muscle/mathematical-biomechanics/fibre-reinforced-hyperelasticity/guccione-strain-energy.md)

## Proof depends on

None.

## Sources

- G. A. Holzapfel and R. W. Ogden, "Constitutive modelling of passive myocardium: a structurally based framework for material characterization", *Philosophical Transactions of the Royal Society A* 367 (2009), 3445–3475, Section 4, Eq. (4.9) and Eq. (4.10), [doi:10.1098/rsta.2009.0091](https://doi.org/10.1098/rsta.2009.0091).
