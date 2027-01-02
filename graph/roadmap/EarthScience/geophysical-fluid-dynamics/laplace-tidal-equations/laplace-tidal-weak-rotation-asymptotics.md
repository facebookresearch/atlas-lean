# Weak-rotation asymptotics of Laplace's tidal equations

Longuet-Higgins (1968) and Hough (1898) state that as the rotation rate tends to zero with the sphere radius and gravity-wave speed held fixed, the free modes of Laplace's tidal equations split into inertia–gravity waves perturbed linearly in the rotation rate and Rossby–Haurwitz planetary waves.

Fix the sphere radius $a > 0$, equivalent depth $H > 0$, gravity $g > 0$, integer zonal wavenumber $s \ge 1$, and total spherical-harmonic degree $n \ge s$. Consider the eigenmodes of [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md) with frequency $\sigma$, dimensionless frequency $\nu = \sigma/(2\Omega)$, and Lamb parameter $\varepsilon = 4\Omega^2 a^2 / (gH)$ in the weak-rotation limit $\Omega \to 0^+$ (equivalently $\varepsilon \to 0^+$ with $g, H, a$ fixed).

1. **Inertia–gravity modes (Class 1).** Longuet-Higgins (1968, Sections 6–7, pp. 534–547) and Hough (1898, Section 6) state that for each $n \ge s$ there are two real gravity branches $\sigma_\pm(\Omega)$ whose Hough functions converge pointwise on $(-1, 1)$ to the associated Legendre function $P_n^s(\mu)$ and whose dimensional frequencies satisfy

    $$
    \sigma_\pm(\Omega) = \pm\frac{\sqrt{g H\,n(n+1)}}{a} - \frac{\Omega s}{n(n+1)} + o(\Omega) \qquad (\Omega \to 0^+),
    $$

    or equivalently in dimensionless variables,

    $$
    \nu_\pm(\varepsilon) = \pm\sqrt{\frac{n(n+1)}{\varepsilon}} - \frac{s}{2n(n+1)} + o(1) \qquad (\varepsilon \to 0^+).
    $$

2. **Planetary Rossby–Haurwitz modes (Class 2).** Longuet-Higgins (1968, Sections 6–7, pp. 534–547) and Hough (1898, Section 6) state that for each $n \ge s$ there is a westward planetary branch whose velocity streamfunction, suitably normalized, has a meridional structure converging pointwise on $(-1, 1)$ to $P_n^s(\mu)$ (the height amplitude tends instead to a combination of $P_{n-1}^s$ and $P_{n+1}^s$, with $P_{s-1}^s := 0$) and whose dimensionless frequency satisfies

    $$
    \nu(\varepsilon) \to -\frac{s}{n(n+1)} \qquad (\varepsilon \to 0^+),
    $$

    matching the linear nondivergent [Rossby–Haurwitz spherical waves](../rossby-waves/rossby-haurwitz-spherical-waves.md) in the rigid-lid limit.

## Remarks

- Longuet-Higgins (1968, Sections 6–7, pp. 534–547) states sharper error terms: $O(\Omega^2)$ in item 1 (equivalently $O(\varepsilon^{1/2})$ for $\nu_\pm$) and $\nu(\varepsilon) = -s/(n(n+1)) + O(\varepsilon)$ in item 2. The statement above keeps the weaker forms $o(\Omega)$ and convergence.

## Depends on

- [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md)
- [Rossby–Haurwitz spherical waves](../rossby-waves/rossby-haurwitz-spherical-waves.md)

## Proof depends on

- [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md)

## Sources

- M. S. Longuet-Higgins, *The eigenfunctions of Laplace's tidal equations over a sphere*, Philos. Trans. R. Soc. Lond. A 262(1132) (1968), 511–607, [DOI:10.1098/rsta.1968.0003](https://doi.org/10.1098/rsta.1968.0003), Sections 6–7, pp. 534–547 (not read; unverified).
- S. S. Hough, *On the application of harmonic analysis to the dynamical theory of the tides. Part II. On the general integration of Laplace's dynamical equations*, Philos. Trans. R. Soc. Lond. A 191 (1898), 139–185, Section 6 (not read; unverified).
