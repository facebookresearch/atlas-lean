# Ventricle inflation and active contraction benchmark data

The **active ventricle benchmark data** keep the geometry and the fixed base of the
[ventricle inflation benchmark data](ventricle-inflation-benchmark.md) and add a fibre field and an active stress, as the
source specifies them.

Let $t \in [0, 1]$ be the transmural coordinate, varying linearly from $0$ on the endocardium to $1$ on the
epicardium, and set

$$r_s(t) = 7 + 3t, \qquad r_l(t) = 17 + 3t, \qquad \alpha(t) = 90 - 180 t$$

(lengths in mm, angles in degrees). With $\mathbf{x}(u, v)$ the ellipsoid parametrization for these radii and
$n(\mathbf{w}) = \mathbf{w} / \lVert \mathbf{w} \rVert$, the fibre direction is

$$\mathbf{f}(u, v) = n\Bigl( \frac{\partial \mathbf{x}}{\partial u} \Bigr) \sin \alpha + n\Bigl( \frac{\partial \mathbf{x}}{\partial v} \Bigr) \cos \alpha,$$

where

$$\frac{\partial \mathbf{x}}{\partial u} = \bigl( r_s \cos u \cos v, \; r_s \cos u \sin v, \; -r_l \sin u \bigr), \qquad \frac{\partial \mathbf{x}}{\partial v} = \bigl( -r_s \sin u \sin v, \; r_s \sin u \cos v, \; 0 \bigr).$$

The passive material obeys the [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md)
with $C = 2$ kPa, $b_f = 8$, $b_t = 2$ and $b_{fs} = 4$, under the incompressibility constraint $J=\det\mathbf F=1$. The source prescribes the stress of this problem by

$$\mathbf{T} = \mathbf{T}_p + T_a \, \mathbf{f} \mathbf{f}^{\mathrm{T}}, \qquad \mathbf{T}_p = \frac{\partial W}{\partial \mathbf{E}}, \qquad T_a = 60 \text{ kPa},$$

where $\mathbf{T}_p$ is the energy-derived passive stress of the Guccione law, $\mathbf{f}$ is the unit column vector in the
fibre direction, and the active stress $T_a \, \mathbf{f} \mathbf{f}^{\mathrm{T}}$ is a constant, homogeneous second Piola–Kirchhoff
stress in the fibre direction. This page states no constraint-reaction term and does not identify $\mathbf{T}$ with the full stress of the constrained
material.

A constant pressure of $15$ kPa acts on the endocardium. Its direction follows the deformed surface normal, and its
magnitude scales with the deformed area. The problem is quasi-static.

This page supplies these data and adds no other boundary condition; it does not define a boundary value problem.

## Remarks

These remarks are background from the source; they are not part of the definition.

- The fibre angle runs from $+90^\circ$ at the endocardium to $-90^\circ$ at the epicardium.
- The apex $u = -\pi$ is a fibre singularity, and the source prescribes no treatment of it.
- The source presents its problem descriptions as complete and reproducible. The boundary data it lists for them are the
  Dirichlet conditions and the applied pressure conditions, given above.
- As for the Guccione law, the source leaves the method of enforcing $J = 1$ to the solver.
- The source leaves the order in which the active stress and the pressure are applied to the solver.

## Depends on

- [Ventricle inflation benchmark data](ventricle-inflation-benchmark.md), for the geometry and the displacement condition
- [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md), for the passive stress

## Proof depends on

## Sources

- S. Land et al., "Verification of cardiac mechanics software: benchmark problems and solutions for testing active and passive material behaviour", *Proceedings of the Royal Society A* 471 (2015), 20150641, <https://doi.org/10.1098/rspa.2015.0641>. Cited from the open-access published version (PubMed Central, PMC4707707): the opening paragraph of Section 2(c), which calls the problem descriptions complete and reproducible and lists their five parts; Section 2(c)(iii), Problem 3: the fibre definition, equations (2.7)–(2.12), with the transmural coordinate and the apical singularity; the passive parameters; the active stress (2.13) with $T_a = 60$ kPa; and the endocardial pressure of 15 kPa. The source states that participants may apply the active stress and the pressure in either order or together, the problem being quasi-static.
