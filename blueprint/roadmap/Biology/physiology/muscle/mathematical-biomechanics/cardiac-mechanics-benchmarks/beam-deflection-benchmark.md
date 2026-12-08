# Beam deflection benchmark data

The **beam benchmark data** are the following data of a test problem of incompressible, static, large-deformation
elasticity, as the source specifies them:

$$\operatorname{div} \boldsymbol{\sigma} = 0, \qquad J = 1 ,$$

where $\boldsymbol{\sigma}$ is the Cauchy stress tensor, $\operatorname{div}$ is the spatial divergence, and
$J = \det \mathbf{F}$ with $\mathbf{F} = \partial\boldsymbol{\chi}/\partial\mathbf{X}$ for the deformation
$\boldsymbol{\chi}$ from reference coordinates $\mathbf X$ to the deformed configuration.

The material obeys the [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md) with
$C = 2$ kPa, $b_f = 8$, $b_t = 2$ and $b_{fs} = 4$.

- **Reference domain:** $[0, 10] \times [0, 1] \times [0, 1]$ mm.
- **Fibres:** the constant direction $(1, 0, 0)$, along the long axis.
- **Displacement condition:** the face $x = 0$ is fixed in all directions.
- **Pressure load:** a pressure of $0.004$ kPa acts on the face $z = 0$. The load follows the deformation: its
    direction follows the deformed surface normal, and its magnitude scales with the deformed area.

This page supplies these data and adds no other boundary condition; it does not define a boundary value problem.

## Remarks

These remarks are background from the source; they are not part of the definition.

- The source presents its problem descriptions as complete and reproducible. The boundary data it lists for them are the
  Dirichlet conditions and the applied pressure conditions, given above.

## Depends on

- [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md), for the constitutive law and the incompressibility constraint

## Proof depends on

## Sources

- S. Land et al., "Verification of cardiac mechanics software: benchmark problems and solutions for testing active and passive material behaviour", *Proceedings of the Royal Society A* 471 (2015), 20150641, <https://doi.org/10.1098/rspa.2015.0641>. Cited from the open-access published version (PubMed Central, PMC4707707): Section 2(a), equations (2.1)–(2.3), with $\boldsymbol{\sigma}$ the Cauchy stress tensor; the opening paragraph of Section 2(c), which calls the problem descriptions complete and reproducible and lists their five parts (geometry, material parameters, fibre directions, Dirichlet conditions, applied pressure conditions); and Section 2(c)(i), Problem 1: geometry, parameters, fibre direction, Dirichlet and pressure conditions, the statement that pressure loads follow the deformed orientation and area.
