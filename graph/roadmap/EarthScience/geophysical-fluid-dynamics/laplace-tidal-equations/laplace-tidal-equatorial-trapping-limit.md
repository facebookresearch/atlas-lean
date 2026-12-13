# Equatorial-trapping limit of Laplace's tidal equations

In the rapid-rotation or shallow-depth limit of Laplace's tidal equations, the low-frequency Hough eigenmodes become exponentially trapped near the equator and their scaled frequencies converge to Matsuno's equatorial beta-plane dispersion relation.

Consider [Laplace's tidal equation](laplace-tidal-equation-separation.md) with Lamb parameter $\varepsilon = 4\Omega^2 a^2 / (gH) > 0$, integer zonal wavenumber $s \ge 1$, and dimensionless frequency $\nu = \sigma/(2\Omega)$. Fix a scaled zonal wavenumber $\hat{k} > 0$, and take the limit $\varepsilon \to \infty$ along the sequence $\varepsilon = (s / \hat{k})^4$ with integer $s \to \infty$, introducing the stretched meridional coordinate $\xi = \varepsilon^{1/4}\mu$.

Then the equatorially trapped eigenfunctions converge (up to normalization) to parabolic cylinder (Hermite–Gaussian) functions in $\xi$, and the scaled frequencies $\hat{\omega} = \nu\,\varepsilon^{1/4}$ converge to the roots of Matsuno's equatorial dispersion relation

$$
\hat{\omega}^2 - \hat{k}^2 - \frac{\hat{k}}{\hat{\omega}} = 2n + 1, \qquad n = 0, 1, 2, \dots,
$$

excluding, for $n = 0$, the spurious root $\hat{\omega} = -\hat{k}$ (leaving the two roots of $\hat{\omega}^2 - \hat{k}\hat{\omega} - 1 = 0$, the mixed Rossby–gravity or Yanai branch), together with the eastward equatorial Kelvin root $\hat{\omega} = \hat{k}$ ($n = -1$).

## Depends on

- [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md)
- [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md)

## Proof depends on

- [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md)

## Sources

- M. S. Longuet-Higgins, *The eigenfunctions of Laplace's tidal equations over a sphere*, Philos. Trans. R. Soc. Lond. A 262(1132) (1968), 511–607, Sections 8–9, pp. 547–560, [DOI:10.1098/rsta.1968.0003](https://doi.org/10.1098/rsta.1968.0003).
- T. Matsuno, *Quasi-geostrophic motions in the equatorial area*, J. Meteorol. Soc. Jpn. 44(1) (1966), 25–43, Section 3, [DOI:10.2151/jmsj1965.44.1_25](https://doi.org/10.2151/jmsj1965.44.1_25).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 8.2, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
