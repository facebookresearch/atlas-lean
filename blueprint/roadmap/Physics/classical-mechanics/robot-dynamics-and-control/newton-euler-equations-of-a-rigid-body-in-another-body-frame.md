# Newton–Euler equations of a rigid body in another body frame

The twist–wrench Newton–Euler equations of a rigid body keep their form in any body-fixed frame, once the spatial inertia matrix is expressed in that frame.

Let a rigid body have center-of-mass frame $\{b\}$ and another body-fixed frame $\{a\}$ with constant transform $T_{ba} \in \mathrm{SE}(3)$; let $\mathcal{V}_a$ and $\mathcal{F}_a$ be the body twist and the applied wrench expressed in $\{a\}$, and $\mathcal{G}_a$ the [spatial inertia matrix in $\{a\}$](spatial-inertia-in-another-body-frame.md).

**Theorem (Lynch–Park, Equation (8.43)).** The [Newton–Euler equations](lie-algebraic-newton-euler-equations-of-a-rigid-body.md) $\mathcal{F}_b = \mathcal{G}_b \dot{\mathcal{V}}_b - [\mathrm{ad}_{\mathcal{V}_b}]^\top \mathcal{G}_b \mathcal{V}_b$ in $\{b\}$ are equivalent to

$$
\mathcal{F}_a = \mathcal{G}_a \dot{\mathcal{V}}_a - [\mathrm{ad}_{\mathcal{V}_a}]^\top \mathcal{G}_a \mathcal{V}_a.
$$

**Proof.** With $\mathcal{V}_b = [\mathrm{Ad}_{T_{ba}}]\mathcal{V}_a$, $\mathcal{F}_a = [\mathrm{Ad}_{T_{ba}}]^\top \mathcal{F}_b$ and $[\mathrm{Ad}_{T_{ba}}][\mathrm{ad}_{\mathcal{V}_a}] = [\mathrm{ad}_{\mathcal{V}_b}][\mathrm{Ad}_{T_{ba}}]$, left-multiplying the $\{b\}$ equation by $[\mathrm{Ad}_{T_{ba}}]^\top$ gives the $\{a\}$ equation, and the steps reverse.

## Depends on

- [Lie-algebraic Newton–Euler equations of a rigid body](lie-algebraic-newton-euler-equations-of-a-rigid-body.md)
- [Spatial inertia in another body frame](spatial-inertia-in-another-body-frame.md)

## Proof depends on

- [Lie-algebraic Newton–Euler equations of a rigid body](lie-algebraic-newton-euler-equations-of-a-rigid-body.md)
- [Spatial inertia in another body frame](spatial-inertia-in-another-body-frame.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 8.2.3, Equation (8.43).
