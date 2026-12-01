# Ventricle inflation benchmark data

The **ventricle inflation benchmark** gives the geometry, material and load data of a test problem of incompressible,
static, large-deformation elasticity, $\operatorname{div} \boldsymbol{\sigma} = 0$ and $J = 1$, on a thick truncated ellipsoid. Parametrize

$$\mathbf{x}(u, v) = \bigl( r_s \sin u \cos v, \; r_s \sin u \sin v, \; r_l \cos u \bigr).$$

The reference domain lies between two surfaces and the base plane $z = 5$ mm, which the ranges of $u$ define:

- the endocardial surface, $r_s = 7$ mm and $r_l = 17$ mm, with $u \in [-\pi, -\arccos(5/17)]$ and $v \in [-\pi, \pi]$;
- the epicardial surface, $r_s = 10$ mm and $r_l = 20$ mm, with $u \in [-\pi, -\arccos(5/20)]$ and $v \in [-\pi, \pi]$.

The material obeys the [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md) with the
isotropic parameters $C = 10$ kPa and $b_f = b_t = b_{fs} = 1$. The base plane is fixed in all directions. A pressure
of $10$ kPa acts on the endocardial surface; its direction follows the deformed surface normal, and its magnitude
scales with the deformed area.

The source does not give the conditions on the epicardium or the rest of the boundary, so these data do not by themselves
fully specify a boundary value problem.

## Depends on

- [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md), for the constitutive law and the incompressibility constraint

## Proof depends on

## Sources

- S. Land et al., "Verification of cardiac mechanics software: benchmark problems and solutions for testing active and passive material behaviour", *Proceedings of the Royal Society A* 471 (2015), 20150641, <https://doi.org/10.1098/rspa.2015.0641>. Read in the open-access published version (PubMed Central full text, MathML of the equations), Section 2(a), equations (2.1)–(2.2), and Section 2(c)(ii), Problem 2: the parametrization (2.6), the endocardial and epicardial surfaces with their ranges of $u$ (MathML gives $\arccos(5/17)$ and $\arccos(5/20)$), the base plane, the parameters, and the Dirichlet and pressure conditions.

    The source lists only the displacement and pressure conditions and states no condition on the rest of the boundary, so this page states none. It prints the stress as $\mathbf{T} = \partial W / \partial \mathbf{E}$ under $J = 1$ without a multiplier, and leaves the method of enforcing incompressibility open; this page does not choose one.
