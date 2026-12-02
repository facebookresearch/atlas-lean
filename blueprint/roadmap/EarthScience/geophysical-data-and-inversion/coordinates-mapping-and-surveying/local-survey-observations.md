# Local survey observations in an east–north–up frame

An idealized survey observation consists of a slope distance, a zenith angle and an azimuth relative to a declared north direction. In a fixed Euclidean east–north–up frame these determine a target offset; a horizontal distance in this model is not automatically a map-grid or ellipsoidal distance.

Let $O$ be the instrument center and $(\mathbf e_E,\mathbf e_N,\mathbf e_U)$ a fixed right-handed orthonormal frame. Up is the chosen local vertical; north is a chosen horizontal reference, and east completes the frame. For field interpretation, see the [reference-surface and datum context](README.md#datums-and-coordinate-reference-systems).

**Definition.** For slope distance $s>0$, zenith angle $0<z<\pi$ measured from up, and azimuth $0\leq\alpha<2\pi$ measured clockwise from north when viewed from above, the **observation-to-offset map** is $F(s,z,\alpha)=(\Delta E,\Delta N,\Delta U)$ with

$$
\Delta E=s\sin z\sin\alpha,\qquad
\Delta N=s\sin z\cos\alpha,\qquad
\Delta U=s\cos z.
$$

The corresponding target offset in the declared frame is $P-O=\Delta E\,\mathbf e_E+\Delta N\,\mathbf e_N+\Delta U\,\mathbf e_U$.

All lengths use the same unit; angles supplied to the trigonometric functions are radians. Convert degrees by multiplying by $\pi/180$.

## Consequences of the observation map

The slope distance is $\sqrt{\Delta E^2+\Delta N^2+\Delta U^2}=s$. The horizontal distance is

$$
h=\sqrt{\Delta E^2+\Delta N^2}=s\sin z>0.
$$

Conversely, from a nonzero offset with $h>0$, recover $z=\arccos(\Delta U/s)$ and the unique $\alpha\in[0,2\pi)$ satisfying $\sin\alpha=\Delta E/h$ and $\cos\alpha=\Delta N/h$. Thus north, east, south and west correspond respectively to $0,\pi/2,\pi,3\pi/2$. Do not use an ordinary arithmetic mean across the azimuth wrap.

## Why the distances agree

The squared horizontal components sum to $s^2\sin^2z$, and adding the vertical square gives $s^2$. These are the elementary sine/cosine identities underlying the [spherical coordinate norm identity](../spherical-point-norm-sq.md), with latitude $\pi/2-z$ and the horizontal axes interchanged. Since $s>0$ and $\sin z>0$, taking nonnegative square roots gives the distances above.

At $z=0$ or $z=\pi$ the forward formulas still define a vertical offset, but azimuth is undefined. At $s=0$ the target is the instrument center and both angles are undefined. Those cases are excluded from the invertible observation model.

## Worked observation and limitations

For $s=100$ m, $z=\pi/3$ and $\alpha=\pi/6$:

$$
(\Delta E,\Delta N,\Delta U)=(25\sqrt3,75,50)\ \mathrm m,
\qquad h=50\sqrt3\ \mathrm m\approx86.60254\ \mathrm m.
$$

The squared offsets sum to $10000\ \mathrm m^2$. A reported distance of $100$ m is therefore not the horizontal distance in this example.

This is a local straight-line model. Instrument calibration, atmospheric refraction, curvature, target/instrument heights and projection scale reductions are omitted. Grid north and magnetic north are not silently substituted for the declared north. For measurement uncertainty, follow [first-order covariance propagation](../../../Physics/quantities-and-measurement/propagation-of-measurement-uncertainty/measurement-function-linearized-variance.md); it is exact for the linearization, not for a general nonlinear observation map.

## Depends on

None.

## Proof depends on

- [Spherical coordinate norm identity](../spherical-point-norm-sq.md)

## Sources

- Penn State GEOG 160, [§5.5 “Land Surveying and Conventional Techniques for Measuring Positions on the Earth's Surface”](https://courses.ems.psu.edu/geog160/node/1926), §§5.5.1–5.5.3: azimuth convention, measuring distance, and combining angle and distance observations.
- University of Texas at Tyler, [CENG 2336 Geomatics, Fall 2026 syllabus](https://www.uttyler.edu/archive/syllabi/college-of-engineering/civil-and-construction-engineering-and-management/civil-engineering/fall-2026/ceng-2336-031-hazirbaba-fall-2026.pdf), outcomes 2–3 and distance/angle lecture topics, for the undergraduate learning outcome.
- OpenStax, [*Calculus Volume 3*, §2.7 “Cylindrical and Spherical Coordinates”](https://openstax.org/books/calculus-volume-3/pages/2-7-cylindrical-and-spherical-coordinates), Theorem 2.16, “Converting among Spherical, Cylindrical, and Rectangular Coordinates.” Substitute $\rho=s$, $\phi=z$, $\theta=\pi/2-\alpha$, with east as $x$ and north as $y$, to obtain the observation formulas.
