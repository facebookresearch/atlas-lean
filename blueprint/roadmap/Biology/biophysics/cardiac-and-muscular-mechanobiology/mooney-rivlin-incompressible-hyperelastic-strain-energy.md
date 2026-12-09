# Mooney–Rivlin incompressible hyperelastic strain-energy function

The Mooney–Rivlin model is a two-parameter isotropic, incompressible hyperelastic constitutive law linear in the first two principal invariants $I_1, I_2$ of the Cauchy–Green deformation tensor, generalizing the Neo-Hookean solid to finite shear and large-strain soft tissues.

**Definition.** Let $\mathbf{F} \in \mathrm{SL}_3(\mathbb{R})$ be an isochoric deformation gradient ($\det\mathbf{F} = 1$), with right Cauchy–Green tensor $\mathbf{C} = \mathbf{F}^{\mathsf{T}}\mathbf{F}$, left Cauchy–Green tensor $\mathbf{B} = \mathbf{F}\mathbf{F}^{\mathsf{T}}$, and principal invariants $I_1 = \operatorname{tr}\mathbf{B} = \operatorname{tr}\mathbf{C}$ and $I_2 = \frac{1}{2}\bigl((\operatorname{tr}\mathbf{B})^2 - \operatorname{tr}(\mathbf{B}^2)\bigr) = \operatorname{tr}(\mathbf{B}^{-1})$. Fix constant material parameters $C_1 > 0$ and $C_2 \ge 0$ (giving small-strain shear modulus $\mu = 2(C_1 + C_2) > 0$).

The **Mooney–Rivlin incompressible strain-energy density** is

$$
W_{\mathrm{MR}}(I_1, I_2) = C_1 (I_1 - 3) + C_2 (I_2 - 3),
$$

with associated incompressible Cauchy stress tensor

$$
\boldsymbol{\sigma} = -p \mathbf{I} + 2 C_1 \mathbf{B} - 2 C_2 \mathbf{B}^{-1},
$$

where $p \in \mathbb{R}$ is the indeterminate hydrostatic pressure enforcing $\det\mathbf{F} = 1$. Setting $C_2 = 0$ yields the **incompressible Neo-Hookean strain energy** $W_{\mathrm{NH}}(I_1) = C_1(I_1 - 3)$.

## Depends on

- [Hyperelastic material](../../physiology/muscle/mathematical-biomechanics/fibre-reinforced-hyperelasticity/hyperelastic-material.md)
- [Strain invariants of a fibre-reinforced solid](../../physiology/muscle/mathematical-biomechanics/fibre-reinforced-hyperelasticity/strain-invariants-of-a-fibre-reinforced-solid.md)

## Proof depends on

None.

## Sources

- M. Mooney, "A theory of large elastic deformation", *Journal of Applied Physics* 11 (1940), 582–592, [doi:10.1063/1.1712836](https://doi.org/10.1063/1.1712836).
- R. S. Rivlin, "Large elastic deformations of isotropic materials. IV. Further developments of the general theory", *Philosophical Transactions of the Royal Society of London A* 241 (1948), 379–397, [doi:10.1098/rsta.1948.0024](https://doi.org/10.1098/rsta.1948.0024).
- G. A. Holzapfel, *Nonlinear Solid Mechanics: A Continuum Approach for Engineering* (Wiley, 2000), Chapter 6, Section 6.5, [ISBN 978-0-471-82319-3](https://www.wiley.com/en-us/Nonlinear+Solid+Mechanics%3A+A+Continuum+Approach+for+Engineering-p-9780471823193).
