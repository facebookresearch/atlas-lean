# Hyperelastic material

A **hyperelastic material** is one whose elastic stress derives from a strain-energy function of the deformation. Let
$\mathbf{F}$ be the deformation gradient, $J = \det \mathbf{F} > 0$, and $\mathbf{B} = \mathbf{F} \mathbf{F}^{\mathrm{T}}$ the left
Cauchy–Green tensor, with principal invariants

$$I_1 = \operatorname{tr} \mathbf{B}, \qquad I_2 = \tfrac{1}{2} \bigl[ (\operatorname{tr} \mathbf{B})^2 - \operatorname{tr}(\mathbf{B}^2) \bigr], \qquad I_3 = \det \mathbf{B} = J^2 .$$

For an isotropic material the strain energy is a function $W(I_1, I_2, I_3)$. With $W_k = \partial W / \partial I_k$, its elastic
Cauchy stress is

$$\mathbf{T}^{\mathrm{e}} = \beta_0 \mathbf{I} + \beta_1 \mathbf{B} + \beta_{-1} \mathbf{B}^{-1}, \qquad \beta_0 = \frac{2}{J} \bigl( I_2 W_2 + I_3 W_3 \bigr), \qquad \beta_1 = \frac{2}{J} W_1, \qquad \beta_{-1} = -2 J W_2 .$$

For an incompressible transversely isotropic material with preferred direction $\mathbf{M}$, the strain energy is a
function $\Psi(I_1, I_2, I_4, I_5)$ of the four [invariants](strain-invariants-of-a-fibre-reinforced-solid.md) of
$\mathbf{C} = \mathbf{F}^{\mathrm{T}} \mathbf{F}$ for that direction; in this paragraph $I_1 = \operatorname{tr} \mathbf{C}$ and
$I_2 = \tfrac{1}{2} [ I_1^2 - \operatorname{tr}(\mathbf{C}^2) ]$ are those invariants of $\mathbf{C}$. With $\psi_k = \partial \Psi / \partial I_k$ and $\mathbf{m} = \mathbf{F} \mathbf{M}$,
its Cauchy stress is

$$\boldsymbol{\sigma} = -p \, \mathbf{I} + 2 \psi_1 \mathbf{B} + 2 \psi_2 \bigl( I_1 \mathbf{B} - \mathbf{B}^2 \bigr) + 2 \psi_4 \, \mathbf{m} \otimes \mathbf{m} + 2 \psi_5 \bigl( \mathbf{m} \otimes \mathbf{B} \mathbf{m} + \mathbf{B} \mathbf{m} \otimes \mathbf{m} \bigr),$$

where $p$ is a hydrostatic pressure. In the description of an incompressible material the hydrostatic pressure is a
Lagrange multiplier, which the deformation alone does not determine.

## Remarks

These remarks are background from the source; they are not part of the definition.

- In the undeformed state, $\mathbf{B} = \mathbf{I}$ and $I_1 = I_2 = 3$, $I_3 = 1$.

## Depends on

- [Strain invariants of a fibre-reinforced solid](strain-invariants-of-a-fibre-reinforced-solid.md), for $\mathbf{C}$, $I_4$, $I_5$ and the fibre invariants

## Proof depends on

## Sources

- R. De Pascalis, I. D. Abrahams and W. J. Parnell, "On nonlinear viscoelastic deformations: a reappraisal of Fung's quasi-linear viscoelastic model", *Proceedings of the Royal Society A* 470 (2014), 20140058, <https://doi.org/10.1098/rspa.2014.0058>, Section 3: $\mathbf{B} = \mathbf{F} \mathbf{F}^{\mathrm{T}}$ and the invariants (3.2); the strain energy (3.13) and the elastic Cauchy stress (3.14)–(3.16); and the values $I_1 = I_2 = 3$, $I_3 = 1$ for $\mathbf{B} = \mathbf{I}$, in the text before (3.21).
- G. A. Holzapfel and R. W. Ogden, "On the tension–compression switch in soft fibrous solids", *European Journal of Mechanics A/Solids* 49 (2015), 561–569, <https://doi.org/10.1016/j.euromechsol.2014.09.005>, Section 2.1.1, equations (21)–(22), and equations (24)–(26), where the pressure is fixed using the lateral boundary conditions.
- T. C. Gasser, R. W. Ogden and G. A. Holzapfel, "Hyperelastic modelling of arterial layers with distributed collagen fibre orientations", *Journal of the Royal Society Interface* 3 (2006), 15–35, <https://doi.org/10.1098/rsif.2005.0073>, Section 3.2, p. 22, after (3.7): in the description of an incompressible material the hydrostatic pressure becomes a Lagrange multiplier, indeterminate from the deformation alone.
