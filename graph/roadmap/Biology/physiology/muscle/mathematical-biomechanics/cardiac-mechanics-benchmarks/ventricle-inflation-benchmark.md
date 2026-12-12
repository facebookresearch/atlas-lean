# Ventricle inflation benchmark data

The **ventricle inflation benchmark data** are the following data of a test problem of incompressible, static,
large-deformation elasticity, $\operatorname{div} \boldsymbol{\sigma} = 0$ and $J = 1$, on a thick truncated ellipsoid, as the source specifies them.
Here $\boldsymbol{\sigma}$ is the Cauchy stress tensor, $\operatorname{div}$ is the spatial divergence, and
$J = \det(\partial\boldsymbol{\chi}/\partial\mathbf X)$ for the deformation $\boldsymbol{\chi}$ from reference
coordinates $\mathbf X$ to the deformed configuration. Parametrize the reference ellipsoidal surfaces by

$$\mathbf{x}(u, v) = \bigl( r_s \sin u \cos v, \; r_s \sin u \sin v, \; r_l \cos u \bigr).$$

The reference domain lies between two surfaces and the base plane $z = 5$ mm, which the ranges of $u$ define:

- the endocardial surface, $r_s = 7$ mm and $r_l = 17$ mm, with $u \in [-\pi, -\arccos(5/17)]$ and $v \in [-\pi, \pi]$;
- the epicardial surface, $r_s = 10$ mm and $r_l = 20$ mm, with $u \in [-\pi, -\arccos(5/20)]$ and $v \in [-\pi, \pi]$.

The material obeys the [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md) with the
isotropic parameters $C = 10$ kPa and $b_f = b_t = b_{fs} = 1$. The base plane is fixed in all directions. A pressure
of $10$ kPa acts on the endocardial surface; its direction follows the deformed surface normal, and its magnitude
scales with the deformed area.

This page supplies these data and adds no other boundary condition; it does not define a boundary value problem.

## Remarks

These remarks are background from the source; they are not part of the definition.

- The source presents its problem descriptions as complete and reproducible. The boundary data it lists for them are the
  Dirichlet conditions and the applied pressure conditions, given above.

## Depends on

- [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md), for the constitutive law and the incompressibility constraint

## Proof depends on

## Sources

- S. Land et al., "Verification of cardiac mechanics software: benchmark problems and solutions for testing active and passive material behaviour", *Proceedings of the Royal Society A* 471 (2015), 20150641, <https://doi.org/10.1098/rspa.2015.0641>. Cited from the open-access published version (PubMed Central, PMC4707707): Section 2(a), equations (2.1)–(2.3), with $\boldsymbol{\sigma}$ the Cauchy stress tensor; the opening paragraph of Section 2(c), which calls the problem descriptions complete and reproducible and lists their five parts; and Section 2(c)(ii), Problem 2: the parametrization (2.6), the endocardial and epicardial surfaces with their ranges of $u$, the base plane, the parameters, the Dirichlet and pressure conditions.
