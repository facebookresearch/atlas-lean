# Elastic-frustration free energy of twisted protein fibers and chiral filament bundles

Helically twisted protein aggregates (such as sickle hemoglobin fibers, amyloid fibrils, and chiral filament bundles) balance surface or stacking attraction against size-dependent bending, extension, and inter-filament geometric frustration energies.

**Definition (Turner–Briehl–Ferrone–Josephs; Grason; Aggeli et al.).** Three continuum models capture elastic frustration in twisted protein fibers and bundles of radius $R > 0$:

**1. (Helical double-strand protein fiber, Turner et al. 2003, Eqs. (1)–(8).)** For a cylindrical fiber of radius $R > 0$, double-strand radius $a > 0$, half-revolution pitch length $\Lambda \gg R$, extensional modulus $E > 0$, interfacial energy $\gamma > 0$, and positive twist-preference Lagrange multiplier $\omega > 0$, the surface and bending–extension energy densities are $F_{\mathrm{surf}} = 2\gamma/R$ (Eq. (2)) and $F_{\mathrm{be}} = E \alpha_3 / \Lambda^4$ with $\alpha_3 = \pi^4(a^2 R^2 / 16 + R^4 / 96)$ (Eqs. (4), (6), (7)), giving the free-energy density (Eq. (8))

$$
G(R, \Lambda) = \frac{2\gamma}{R} + \frac{E \alpha_3(R)}{\Lambda^4} - \frac{\omega}{\Lambda}.
$$

**2. (Twisted 2D-ordered chiral filament bundle, Grason 2016, Section III.B.2, Eq. (14).)** For a cylindrical bundle of radius $R > 0$, length $L > 0$, and uniform twist rate $\Omega$ with chiral preferred double-twist $\Omega_0$, twist modulus $K_2 > 0$, bend modulus $K_3 > 0$, and 2D inter-filament array modulus $Y > 0$, the frustration energy per unit volume is

$$
\frac{F_{\mathrm{frust}}}{\pi R^2 L} = 2 K_2 (\Omega - \Omega_0)^2 + \frac{K_3}{4} \Omega^4 R^2 + \frac{Y}{184} (\Omega R)^4.
$$

**3. (Stacked chiral $\beta$-sheet ribbons, Aggeli et al. 2001, Eq. (3).)** In a fibril of helical pitch $h_{\mathrm{fibril}}$ ($\gamma_{\mathrm{tw}} = 2\pi / h_{\mathrm{fibril}}$), a ribbon at radial offset $\rho$ from the axis incurs bending curvature $\nu = \gamma_{\mathrm{tw}}^2 \rho / (1 + \gamma_{\mathrm{tw}}^2 \rho^2)$ and twist $\theta = \gamma_{\mathrm{tw}} / (1 + \gamma_{\mathrm{tw}}^2 \rho^2)$ relative to its isolated preferred twist $\theta_0 = 2\pi / h_{\mathrm{ribbon}}$, generating a distortion cost $\varepsilon_{\mathrm{elast}}$ that grows with the number of stacked ribbons.

## Depends on

- [Geometrically frustrated self-assembly free-energy density](../geometrically-frustrated-self-assembly/geometrically-frustrated-assembly-free-energy-density.md)

## Proof depends on

None.

## Sources

- M. S. Turner, R. W. Briehl, F. A. Ferrone, and R. Josephs, "Twisted protein aggregates and disease: the stability of sickle hemoglobin fibers", *Physical Review Letters* 90 (2003), 128103, Eqs. (1)–(8), [doi:10.1103/PhysRevLett.90.128103](https://doi.org/10.1103/PhysRevLett.90.128103).
- G. M. Grason, "Perspective: Geometrically frustrated assemblies", *The Journal of Chemical Physics* 145 (2016), 110901, Section III.B.2, Eq. (14), [doi:10.1063/1.4962629](https://doi.org/10.1063/1.4962629).
- A. Aggeli, I. A. Nyrkova, M. Bell, R. Harding, L. Carrick, T. C. B. McLeish, A. N. Semenov, and N. Boden, "Hierarchical self-assembly of chiral rod-like molecules as a model for peptide $\beta$-sheet tapes, ribbons, fibrils, and fibers", *Proceedings of the National Academy of Sciences* 98 (2001), 11857–11862, Eq. (3), [doi:10.1073/pnas.191250198](https://doi.org/10.1073/pnas.191250198).
