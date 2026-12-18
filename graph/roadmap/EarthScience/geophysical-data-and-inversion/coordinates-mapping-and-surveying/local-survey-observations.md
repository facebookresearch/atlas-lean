# Local survey observations in an east–north–up frame

An idealized survey observation consists of a slope distance, a zenith angle and an azimuth relative to a declared north direction. In a fixed Euclidean east–north–up frame these determine a target offset; a horizontal distance in this model is not automatically a map-grid or ellipsoidal distance.

Let $O$ be the instrument center and $(\mathbf e_E,\mathbf e_N,\mathbf e_U)$ a fixed right-handed orthonormal frame. Up is the chosen local vertical; north is a chosen horizontal reference, and east completes the frame. For field interpretation, see the [reference-surface and datum context](README.md#datums-and-coordinate-reference-systems).

**Definition.** For real inputs $s, z, \alpha$ the **observation-to-offset map** is

$$
F(s,z,\alpha)=\bigl(s\sin z\sin\alpha,\ s\sin z\cos\alpha,\ s\cos z\bigr).
$$

For a survey observation, $s$ is the slope distance, $z$ is the zenith angle, measured from up, and $\alpha$ is the azimuth, measured clockwise from north; both angles are in radians. The corresponding target offset in the declared frame is $P-O=\Delta E\,\mathbf e_E+\Delta N\,\mathbf e_N+\Delta U\,\mathbf e_U$, where $(\Delta E,\Delta N,\Delta U)=F(s,z,\alpha)$. All lengths use the same unit; convert degrees by multiplying by $\pi/180$.

## Remarks

The source's claims beyond the statement above. The slope norm, the angle from up, the horizontal length, the azimuth and the orientation of the frame for an observation with $s>0$, $0<z<\pi$ and $0\leq\alpha<2\pi$ are stated on [Survey Observation enu](survey-observation-enu.md).

## Sources

- Penn State GEOG 160, [§5.5 “Land Surveying and Conventional Techniques for Measuring Positions on the Earth's Surface”](https://courses.ems.psu.edu/geog160/node/1926), §§5.5.1–5.5.3: azimuth convention, measuring distance, and combining angle and distance observations.
- University of Texas at Tyler, [CENG 2336 Geomatics, Fall 2026 syllabus](https://www.uttyler.edu/archive/syllabi/college-of-engineering/civil-and-construction-engineering-and-management/civil-engineering/fall-2026/ceng-2336-031-hazirbaba-fall-2026.pdf), outcomes 2–3 and distance/angle lecture topics, for the undergraduate learning outcome.
- OpenStax, [*Calculus Volume 3*, §2.7 “Cylindrical and Spherical Coordinates”](https://openstax.org/books/calculus-volume-3/pages/2-7-cylindrical-and-spherical-coordinates), Theorem 2.16, “Converting among Spherical, Cylindrical, and Rectangular Coordinates.” Substitute $\rho=s$, $\phi=z$, $\theta=\pi/2-\alpha$, with east as $x$ and north as $y$, to obtain the observation formulas.
