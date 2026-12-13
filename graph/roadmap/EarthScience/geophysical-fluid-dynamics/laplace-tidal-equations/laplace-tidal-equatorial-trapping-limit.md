# Equatorial-trapping limit of Laplace's tidal equations

In the fixed-wavenumber, large-Lamb-parameter limit of Laplace's tidal equation, the inverted Hough eigenvalue branches and rescaled equatorial modes approach the $k \to 0$ inertia–gravity, mixed Rossby–gravity, Rossby, and Kelvin limits of Matsuno's equatorial $\beta$-plane spectrum.

Fix an integer zonal wavenumber $s \ge 1$ and let the Lamb parameter $\varepsilon \to +\infty$, introducing the stretched equatorial coordinate $\xi = \varepsilon^{1/4}\mu$. For each $\varepsilon > 0$, let $(\nu(\varepsilon), \Theta_\varepsilon)$ denote eigenpairs of [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md), where $\nu(\varepsilon)$ solves the inverted eigenvalue relation $\varepsilon_j(s, \nu(\varepsilon)) = \varepsilon$ with $\Theta_\varepsilon$ regular at $\mu = \pm 1$, and let $\hat{v}_\varepsilon(\mu)$ denote the corresponding meridional velocity amplitude. Then as $\varepsilon \to +\infty$ at fixed $s$:

1. **Inertia–gravity and mixed Rossby–gravity branches.** For each integer $n \ge 0$, there exist eigenvalue branches $\nu_\pm(\varepsilon)$ at fixed $s$ satisfying

    $$
    \nu_\pm(\varepsilon)\,\varepsilon^{1/4} \to \pm\sqrt{2n + 1} \qquad (\varepsilon \to \infty),
    $$

    where for $n = 0$ the positive branch is the eastward inertia–gravity mode ($\nu_+\varepsilon^{1/4} \to +1$) and the negative branch is the westward mixed Rossby–gravity (Yanai) mode ($\nu_-\varepsilon^{1/4} \to -1$).

2. **Planetary Rossby branches.** For each integer $n \ge 1$, there exists a westward planetary eigenvalue branch $\nu(\varepsilon)$ at fixed $s$ satisfying

    $$
    \nu(\varepsilon)\,\varepsilon^{1/2} \to -\frac{s}{2n + 1} \qquad (\varepsilon \to \infty).
    $$

3. **Equatorial Kelvin branch.** There exists a unique eastward eigenvalue branch $\nu(\varepsilon)$ at fixed $s$ satisfying

    $$
    \nu(\varepsilon)\,\varepsilon^{1/2} \to s \qquad (\varepsilon \to \infty),
    $$

    whose rescaled height amplitude $\Theta_\varepsilon(\varepsilon^{-1/4}\xi)$ approaches (up to normalization) the equatorial Kelvin Gaussian $e^{-\xi^2/2}$ of [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md) with $\hat{v}_\varepsilon \to 0$.

4. **Hermite–Gaussian meridional structure.** For each meridional mode in items 1–2 of index $n$, the rescaled meridional velocity amplitude $\hat{v}_\varepsilon(\varepsilon^{-1/4}\xi)$ approaches (up to normalization) the Hermite–Gaussian eigenfunction $\psi_n(\xi) = H_n(\xi)\,e^{-\xi^2/2}$ of [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md) (with the corresponding height amplitude $\Theta_\varepsilon(\varepsilon^{-1/4}\xi)$ a linear combination of $\psi_{n+1}(\xi)$ and $\psi_{n-1}(\xi)$), matching the $\hat{k} = s\varepsilon^{-1/4} \to 0$ limits of Matsuno's equatorial $\beta$-plane dispersion relation $\hat{\omega}^2 - \hat{k}^2 - \hat{k}/\hat{\omega} = 2n + 1$.

## Depends on

- [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md)
- [Matsuno equatorial wave spectrum and the equatorial Kelvin wave](../rotating-shallow-water-waves/equatorial-beta-plane-kelvin-and-matsuno-waves.md)

## Proof depends on

None.

## Sources

- M. S. Longuet-Higgins, *The eigenfunctions of Laplace's tidal equations over a sphere*, Philos. Trans. R. Soc. Lond. A 262(1132) (1968), 511–607, Section 8, pp. 547–556, [DOI:10.1098/rsta.1968.0003](https://doi.org/10.1098/rsta.1968.0003).
- T. Matsuno, *Quasi-geostrophic motions in the equatorial area*, J. Meteorol. Soc. Jpn. 44(1) (1966), 25–43, Section 3, eqs. (8)–(12), [DOI:10.2151/jmsj1965.44.1_25](https://doi.org/10.2151/jmsj1965.44.1_25).
- A. E. Gill, *Atmosphere–Ocean Dynamics*, Academic Press (1982), Sections 11.5–11.6, pp. 435–447.
