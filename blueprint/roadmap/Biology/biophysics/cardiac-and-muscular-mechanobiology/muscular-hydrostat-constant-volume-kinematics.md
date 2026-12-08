# Muscular-hydrostat constant-volume cylindrical kinematics

A muscular hydrostat is a soft-tissue actuator devoid of rigid skeletal elements whose incompressible fluid-rich musculature ($J = \det\mathbf{F} = 1$) converts radial or transverse contraction directly into axial elongation via constant-volume kinematics.

**Definition.** Consider a homogeneous axisymmetric right circular cylinder of reference radius $R_0 > 0$, reference length $L_0 > 0$, and constant volume $V = \pi R_0^2 L_0 > 0$, undergoing a uniform axisymmetric **isochoric (volume-preserving) deformation** to radius $R > 0$ and length $L > 0$ with axial stretch $\lambda_z = L / L_0 > 0$ and radial/circumferential stretch $\lambda_r = \lambda_\theta = R / R_0 > 0$.

The **constant-volume constraint** $\det\mathbf{F} = \lambda_r \lambda_\theta \lambda_z = 1$ (equivalently $L R^2 = L_0 R_0^2 = V/\pi$) fixes the axisymmetric cylindrical deformation gradient in physical cylindrical components as

$$
\mathbf{F}(\lambda_z) = \operatorname{diag}\!\left(\lambda_z^{-1/2},\, \lambda_z^{-1/2},\, \lambda_z\right), \qquad R(L) = R_0 \sqrt{\frac{L_0}{L}} = \sqrt{\frac{V}{\pi L}},
$$

with exact differential radial–axial coupling

$$
\frac{dR}{R} = -\frac{1}{2}\, \frac{dL}{L}.
$$

Because $L > 0$ and $R > 0$, all stretch ratios and denominators are strictly positive, and transverse contraction ($\lambda_r < 1$) mechanically produces axial elongation ($\lambda_z = \lambda_r^{-2} > 1$) without a rigid skeleton.

## Depends on

- [Hyperelastic material](../../physiology/muscle/mathematical-biomechanics/fibre-reinforced-hyperelasticity/hyperelastic-material.md)
- [Sliding-filament model of sarcomere shortening](../../physiology/muscle/sliding-filament-model.md)

## Proof depends on

None.

## Sources

- W. M. Kier and K. K. Smith, "Tongues, tentacles and trunks: the biomechanics of movement in muscular-hydrostats", *Zoological Journal of the Linnean Society* 83 (1985), 307–324, Section "Biomechanics of muscular-hydrostats", [doi:10.1111/j.1096-3642.1985.tb01178.x](https://doi.org/10.1111/j.1096-3642.1985.tb01178.x).
- A. Goriely and M. Tabor, "Rotation, inversion and perversion in anisotropic elastic cylindrical tubes and membranes", *Proceedings of the Royal Society A* 469 (2013), 20130011, Section 2, [doi:10.1098/rspa.2013.0011](https://doi.org/10.1098/rspa.2013.0011).
