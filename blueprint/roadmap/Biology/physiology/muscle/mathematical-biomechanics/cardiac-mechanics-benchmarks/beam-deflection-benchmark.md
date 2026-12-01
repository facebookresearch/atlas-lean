# Beam deflection benchmark data

The **beam benchmark** gives the geometry, material and load data of a test problem of incompressible, static,
large-deformation elasticity:

$$\operatorname{div} \boldsymbol{\sigma} = 0, \qquad J = 1 .$$

The material obeys the [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md) with
$C = 2$ kPa, $b_f = 8$, $b_t = 2$ and $b_{fs} = 4$.

- **Reference domain:** $[0, 10] \times [0, 1] \times [0, 1]$ mm.
- **Fibres:** the constant direction $(1, 0, 0)$, along the long axis.
- **Displacement condition:** the face $x = 0$ is fixed in all directions.
- **Pressure load:** a pressure of $0.004$ kPa acts on the face $z = 0$. The load follows the deformation: its
    direction follows the deformed surface normal, and its magnitude scales with the deformed area.

The source does not give the conditions on the rest of the boundary, so these data do not by themselves fully
specify a boundary value problem.

## Depends on

- [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md), for the constitutive law and the incompressibility constraint

## Proof depends on

## Sources

- S. Land et al., "Verification of cardiac mechanics software: benchmark problems and solutions for testing active and passive material behaviour", *Proceedings of the Royal Society A* 471 (2015), 20150641, <https://doi.org/10.1098/rspa.2015.0641>. Read in the open-access published version (PubMed Central full text, MathML of the equations), Section 2(a), equations (2.1)–(2.3), and Section 2(c)(i), Problem 1: geometry, parameters, fibre direction, Dirichlet and pressure conditions, and the statement that pressure loads follow the deformed orientation and area.

    The source lists only the displacement and pressure conditions and states no condition on the rest of the boundary, so this page states none. It prints the stress as $\mathbf{T} = \partial W / \partial \mathbf{E}$ under $J = 1$ without a multiplier, and leaves the method of enforcing incompressibility open; this page does not choose one.
