# Global spectral classification of Hough eigenfunctions

Longuet-Higgins (1968) states that for every positive Lamb parameter and every integer zonal wavenumber $s \ge 1$, the free-mode spectrum of Laplace's tidal equations is real and discrete, decomposes into symmetric and antisymmetric parity classes, and connects the weak-rotation spherical-harmonic modes continuously to the rapid-rotation equatorial modes.

Fix integer zonal wavenumber $s \ge 1$ and Lamb parameter $\varepsilon > 0$ in [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md). Because the operator commutes with reflection $\mu \mapsto -\mu$, the spectrum splits into even (equatorially symmetric $\Theta$) and odd (equatorially antisymmetric $\Theta$) modes. Longuet-Higgins (1968, Sections 4–10, pp. 518–565) states the global classification: all free eigenfrequencies $\nu(\varepsilon)$ are real and discrete, accumulate only at $\nu = 0$ and $\nu = \pm\infty$, and connect the weak-rotation Class 1 (eastward and westward inertia–gravity) and Class 2 (westward planetary) branches smoothly to the large-$\varepsilon$ Matsuno equatorial modes, with the lowest eastward Class 1 mode becoming the equatorial Kelvin mode and the lowest westward Class 2 mode becoming the mixed Rossby–gravity (Yanai) mode.

## Expansion

To make this global spectral classification fully formal and unambiguous, following the route that Longuet-Higgins (1968, Sections 4–10) describes:

1. Formulate the self-adjoint Hilbert-space realization of the coupled streamfunction–potential system (avoiding the apparent singularity at $\mu = \pm\nu$) on $L^2(S^2)$ split by equatorial parity.
2. Prove discreteness, reality, and absence of finite nonzero accumulation points of the spectrum for every $\varepsilon > 0$.
3. Establish a precise nodal-index and parity-preserving labeling convention for the continuous branches $\nu_j(\varepsilon)$ across $\varepsilon \in (0, \infty)$, proving simplicity within fixed parity and identifying the exact bijection between the $\varepsilon \to 0^+$ spherical-harmonic index $n \ge s$ and the $\varepsilon \to \infty$ Matsuno index (including the $n = s$ eastward Kelvin and westward Yanai transitions).

## Depends on

- [Laplace's tidal equation and Hough eigenvalue problem](laplace-tidal-equation-separation.md)
- [Weak-rotation asymptotics of Laplace's tidal equations](laplace-tidal-weak-rotation-asymptotics.md)
- [Equatorial-trapping limit of Laplace's tidal equations](laplace-tidal-equatorial-trapping-limit.md)

## Proof depends on

None.

## Sources

- M. S. Longuet-Higgins, *The eigenfunctions of Laplace's tidal equations over a sphere*, Philos. Trans. R. Soc. Lond. A 262(1132) (1968), 511–607, [DOI:10.1098/rsta.1968.0003](https://doi.org/10.1098/rsta.1968.0003), Sections 4–10, pp. 518–565 (not read; unverified).
