# Kiselev–Šverák double-exponential vorticity gradient growth in 2D Euler

On the unit disk, smooth odd-symmetric solutions of the two-dimensional incompressible Euler equations achieve genuine double-exponential-in-time growth of the vorticity gradient, proving sharpness of the double-exponential upper bound.

**Theorem (Kiselev–Šverák, Theorem 1.1 and Section 3).** Let $D := \{x \in \mathbb{R}^2 : |x| < 1\}$ be the open unit disk. There exist a constant $c > 0$ and smooth initial vorticity data $\omega_0 \in C^\infty(\overline{D})$ with $\|\nabla\omega_0\|_{L^\infty(D)} / \|\omega_0\|_{L^\infty(D)} > 1$ (constructed in Section 3 with odd reflection symmetry $\omega_0(-x_1, x_2) = -\omega_0(x_1, x_2)$ and nonnegativity $\omega_0 \ge 0$ in the right half-disk $D^+ := \{x \in D : x_1 > 0\}$) such that the unique global smooth solution of the two-dimensional incompressible Euler equations on $D$ satisfies

$$
\frac{\|\nabla \omega(\cdot, t)\|_{L^\infty(D)}}{\|\omega_0\|_{L^\infty(D)}} \ge \left( \frac{\|\nabla \omega_0\|_{L^\infty(D)}}{\|\omega_0\|_{L^\infty(D)}} \right)^{c \exp\left( c \|\omega_0\|_{L^\infty(D)} t \right)}
$$

for all $t \ge 0$.

## Depends on

- [Yudovich global well-posedness and double-exponential bound for 2D Euler](yudovich-global-well-posedness-for-2d-euler.md)
- [Vorticity](../vorticity.md)
- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)
- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Odd-symmetric half-disk Biot–Savart law](kiselev-sverak-half-disk-biot-savart-law.md)
- [Near-boundary velocity asymptotics for odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md)
- [Logarithmic lower bound for the nonlocal vorticity integral](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md)
- [Kiselev–Šverák region below the diagonal](kiselev-sverak-region-below-the-diagonal.md)
- [Vorticity trapping between moving vertical boundaries](kiselev-sverak-trapped-vorticity-region.md)
- [Boundary squeezing and double-exponential decay](kiselev-sverak-boundary-squeezing-inequality.md)
- [Normalized double-exponential vorticity gradient lower bound](kiselev-sverak-normalized-vorticity-gradient-lower-bound.md)

## Proof depends on

- [Yudovich global well-posedness and double-exponential bound for 2D Euler](yudovich-global-well-posedness-for-2d-euler.md)
- [Odd-symmetric half-disk Biot–Savart law](kiselev-sverak-half-disk-biot-savart-law.md)
- [Near-boundary velocity asymptotics for odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md)
- [Logarithmic lower bound for the nonlocal vorticity integral](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md)
- [Vorticity trapping between moving vertical boundaries](kiselev-sverak-trapped-vorticity-region.md)
- [Boundary squeezing and double-exponential decay](kiselev-sverak-boundary-squeezing-inequality.md)
- [Normalized double-exponential vorticity gradient lower bound](kiselev-sverak-normalized-vorticity-gradient-lower-bound.md)

## Expansion

Complete the Section 3 scaling, local elliptic or direct estimate, Green-function expansion, and tail estimates for the near-boundary velocity asymptotics. Establish odd-symmetry and sign preservation, the half-disk kernel conventions and singular cases, and the vorticity-distribution and radial-arrangement steps for the logarithmic integral bound. In Section 4, justify the strict-slice velocity extrema and their regularity, the compatible smooth initial-data construction, and the moving-boundary trapping argument. Put the integral comparisons, Gronwall estimate, global positivity and ordering of the moving bounds, boundary-characteristic comparison, and final gradient-norm comparison on result pages. Relate the closed disk centered at $(0,1)$ in Sections 3–4 to the open disk centered at the origin in the statement, and make the vorticity-amplitude and time rescaling explicit.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Theorem 1.1 and Section 3, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
