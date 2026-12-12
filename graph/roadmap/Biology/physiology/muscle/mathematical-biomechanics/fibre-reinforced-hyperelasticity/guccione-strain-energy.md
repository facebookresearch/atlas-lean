# Guccione strain energy

The **Guccione strain energy** is a transversely isotropic constitutive law for incompressible passive myocardium. At
each point, take a local orthonormal frame $\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3$ with the fibre direction along
$\mathbf{e}_1$. Let $E_{ij}$ be the components in that frame of the Green–Lagrange strain
$\mathbf{E} = \tfrac{1}{2} ( \mathbf{F}^{\mathrm{T}} \mathbf{F} - \mathbf{I} )$. With material parameters $C$, $b_f$, $b_t$ and $b_{fs}$, the
strain energy is

$$W = \frac{C}{2} \bigl( e^{Q} - 1 \bigr),$$

$$Q = b_f E_{11}^2 + b_t \bigl( E_{22}^2 + E_{33}^2 + E_{23}^2 + E_{32}^2 \bigr) + b_{fs} \bigl( E_{12}^2 + E_{21}^2 + E_{13}^2 + E_{31}^2 \bigr).$$

The material is fully incompressible, $J = \det \mathbf{F} = 1$. The **energy-derived stress** of the law is
$\mathbf{T}_W = \partial W / \partial \mathbf{E}$. The source relates the second Piola–Kirchhoff stress
$\mathbf{T} = J \mathbf{F}^{-1} \boldsymbol{\sigma} \mathbf{F}^{-\mathrm{T}}$ to the energy by $\mathbf{T} = \partial W / \partial \mathbf{E}$ under this constraint.
This page states no constraint-reaction term and does not identify $\mathbf{T}_W$ with the full stress of the constrained material.

## Remarks

These remarks are background from the source; they are not part of the definition.

- The source leaves the method of enforcing the constraint, a Lagrange multiplier or a penalty, to the numerical solver.

## Depends on

- [Strain invariants of a fibre-reinforced solid](strain-invariants-of-a-fibre-reinforced-solid.md), for $\mathbf{F}$, $\mathbf{C}$ and $J$
- [Hyperelastic material](hyperelastic-material.md), for stress derived from a strain energy

## Proof depends on

## Sources

- S. Land et al., "Verification of cardiac mechanics software: benchmark problems and solutions for testing active and passive material behaviour", *Proceedings of the Royal Society A* 471 (2015), 20150641, <https://doi.org/10.1098/rspa.2015.0641>. Cited from the open-access published version (PubMed Central, PMC4707707): Section 2(a), the definition of $\mathbf{E}$ and equations (2.2)–(2.3); Section 2(b), equations (2.4)–(2.5), with $E_{ij}$ in a local orthonormal frame with fibres along $\mathbf{e}_1$, and the statement that participants used Lagrange multiplier methods and quasi-incompressible penalty approaches.
- J. M. Guccione, K. D. Costa and A. D. McCulloch, "Finite element stress analysis of left ventricular mechanics in the beating dog heart", *Journal of Biomechanics* 28 (1995), 1167–1177, <https://doi.org/10.1016/0021-9290(94)00174-3>, to which the source above attributes the law.
