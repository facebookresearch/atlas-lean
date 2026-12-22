# Laplace's tidal equation and Hough eigenvalue problem

Hough (1898) and Longuet-Higgins (1968) state that free harmonic oscillations of a thin uniform-depth fluid layer on a rotating sphere reduce to a singular self-adjoint Sturm–Liouville eigenvalue problem on $[-1, 1]$ for the meridional structure (Hough) functions.

Let $S^2_a$ be a sphere of radius $a > 0$ rotating at angular rate $\Omega > 0$, covered by a thin fluid layer of constant equivalent depth $H > 0$ under gravity $g > 0$. Write $\mu = \sin\phi \in (-1, 1)$ for the sine of latitude, and consider the linearized shallow-water equations for perturbations $(u, v, \eta)$ proportional to $e^{i(s\lambda - \sigma t)}$ with integer zonal wavenumber $s \ge 0$ and real frequency $\sigma \neq 0$, setting the dimensionless frequency $\nu = \sigma/(2\Omega)$ and Lamb's parameter $\varepsilon = 4\Omega^2 a^2 / (gH) > 0$.

Hough (1898, Sections 1–5), Longuet-Higgins (1968, Sections 2–3, pp. 512–518) and Gill (1982, Section 11.4) state that eliminating the horizontal velocity components $(u, v)$ wherever $\nu^2 \neq \mu^2$ reduces the system to **Laplace's tidal equation** for the meridional height amplitude $\Theta(\mu)$ on $(-1, 1)$:

$$
\mathcal{L}_{s, \nu}\Theta := \frac{d}{d\mu}\!\left(\frac{1 - \mu^2}{\nu^2 - \mu^2}\,\frac{d\Theta}{d\mu}\right) - \frac{1}{\nu^2 - \mu^2}\!\left(-\frac{s}{\nu}\,\frac{\nu^2 + \mu^2}{\nu^2 - \mu^2} + \frac{s^2}{1 - \mu^2}\right)\Theta = -\varepsilon\,\Theta,
$$

with regularity at the poles $\mu = \pm 1$ (and regularity across the apparent singularities $\mu = \pm\nu$ when $|\nu| < 1$). Longuet-Higgins (1968, Sections 2–3, pp. 512–518) states further that the velocity streamfunction and potential satisfy an equivalent coupled algebraic–differential system with no singularity at $\mu = \pm\nu$, and that for each fixed $s \ge 0$ and fixed $\nu \in \mathbb{R} \setminus \{0\}$ the operator $\mathcal{L}_{s, \nu}$ is symmetric on $L^2(-1, 1)$, so that its eigenfunctions (the Hough functions) with distinct eigenvalues $\varepsilon$ are orthogonal in $L^2(-1, 1)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. S. Hough, *On the application of harmonic analysis to the dynamical theory of the tides. Part II. On the general integration of Laplace's dynamical equations*, Philos. Trans. R. Soc. Lond. A 191 (1898), 139–185 (abstract in Proc. R. Soc. Lond. 62 (1898), 209–210, [DOI:10.1098/rspl.1897.0099](https://doi.org/10.1098/rspl.1897.0099)), Sections 1–5 (not read; unverified).
- M. S. Longuet-Higgins, *The eigenfunctions of Laplace's tidal equations over a sphere*, Philos. Trans. R. Soc. Lond. A 262(1132) (1968), 511–607, [DOI:10.1098/rsta.1968.0003](https://doi.org/10.1098/rsta.1968.0003), Sections 2–3, pp. 512–518 (not read; unverified).
- A. E. Gill, *Atmosphere–Ocean Dynamics*, Academic Press (1982), [ScienceDirect](https://www.sciencedirect.com/bookseries/international-geophysics/vol/30), Section 11.4 (not read; unverified).
