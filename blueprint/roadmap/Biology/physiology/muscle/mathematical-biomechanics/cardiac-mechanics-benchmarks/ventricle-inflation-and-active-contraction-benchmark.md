# Ventricle inflation and active contraction benchmark data

The **active ventricle benchmark** keeps the geometry and the fixed base of the
[ventricle inflation benchmark](ventricle-inflation-benchmark.md). It adds a fibre field and an active stress.

Let $t \in [0, 1]$ be the transmural coordinate, varying linearly from $0$ on the endocardium to $1$ on the
epicardium, and set

$$r_s(t) = 7 + 3t, \qquad r_l(t) = 17 + 3t, \qquad \alpha(t) = 90 - 180 t$$

(lengths in mm, angles in degrees). With $\mathbf{x}(u, v)$ the ellipsoid parametrization for these radii and
$n(\mathbf{w}) = \mathbf{w} / \lVert \mathbf{w} \rVert$, the fibre direction is

$$\mathbf{f}(u, v) = n\Bigl( \frac{\partial \mathbf{x}}{\partial u} \Bigr) \sin \alpha + n\Bigl( \frac{\partial \mathbf{x}}{\partial v} \Bigr) \cos \alpha,$$

where

$$\frac{\partial \mathbf{x}}{\partial u} = \bigl( r_s \cos u \cos v, \; r_s \cos u \sin v, \; -r_l \sin u \bigr), \qquad \frac{\partial \mathbf{x}}{\partial v} = \bigl( -r_s \sin u \sin v, \; r_s \sin u \cos v, \; 0 \bigr).$$

So the fibre angle runs from $+90^\circ$ at the endocardium to $-90^\circ$ at the epicardium. The field is singular at
the apex $u = -\pi$, and the source prescribes no treatment of that singularity.

The passive material obeys the [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md)
with $C = 2$ kPa, $b_f = 8$, $b_t = 2$ and $b_{fs} = 4$. The source adds a constant,
homogeneous active stress along the fibres to the elastic contribution of the second Piola–Kirchhoff stress:

$$\mathbf{T} = \mathbf{T}_p + T_a \, \mathbf{f} \mathbf{f}^{\mathrm{T}}, \qquad \mathbf{T}_p = \frac{\partial W}{\partial \mathbf{E}}, \qquad T_a = 60 \text{ kPa},$$

Here $\mathbf{T}$ denotes the source's reported elastic-plus-active contribution, not the full constrained stress.
The incompressibility multiplier is absent from the printed expression, as on the Guccione strain-energy page.

A constant pressure of $15$ kPa acts on the endocardium. Its direction follows the deformed surface normal, and its
magnitude scales with the deformed area. The problem is quasi-static, and the source leaves the order in which the active stress and the pressure are
applied to the solver.

The source does not give the conditions on the epicardium or the rest of the boundary, so these data do not by
themselves fully specify a boundary value problem.

## Depends on

- [Ventricle inflation benchmark data](ventricle-inflation-benchmark.md), for the geometry and the displacement condition
- [Guccione strain energy](../fibre-reinforced-hyperelasticity/guccione-strain-energy.md), for the passive stress

## Proof depends on

## Sources

- S. Land et al., "Verification of cardiac mechanics software: benchmark problems and solutions for testing active and passive material behaviour", *Proceedings of the Royal Society A* 471 (2015), 20150641, <https://doi.org/10.1098/rspa.2015.0641>. Read in the open-access published version (PubMed Central full text, MathML of the equations), Section 2(c)(iii), Problem 3: the fibre definition, equations (2.7)–(2.12), with the transmural coordinate and the apical singularity; the passive parameters; the active stress (2.13) with $T_a = 60$ kPa; and the endocardial pressure of 15 kPa. The source states that participants may apply the active stress and the pressure in either order or together, the problem being quasi-static.

    The source lists only the displacement and pressure conditions and states no condition on the rest of the boundary, so this page states none. It prints the stress as $\mathbf{T} = \partial W / \partial \mathbf{E}$ under $J = 1$ without a multiplier, and leaves the method of enforcing incompressibility open; this page does not choose one.
