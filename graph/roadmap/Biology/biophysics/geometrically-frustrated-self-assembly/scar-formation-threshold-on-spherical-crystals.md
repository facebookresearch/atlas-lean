# Grain-boundary scar formation threshold on large spherical crystals

On a rigid spherical crystal of radius $R > 0$ and lattice spacing $a \ll R$, twelve isolated five-fold disclinations become energetically unstable above a critical size ratio $(R/a)_c$, relieving elastic energy by nucleating linear chains of $5$–$7$ dislocations (grain-boundary scars) radiating from each disclination.

**Theorem (Bowick–Nelson–Travesset; Bausch et al.).** Consider the Bowick–Nelson–Travesset continuum elastic energy $E_{\mathrm{el}} + N_{\mathrm{disl}} E_c$ of a triangular crystalline monolayer of lattice spacing $a > 0$, 2D Young's modulus $Y > 0$, and dislocation core energy $E_c > 0$ on a rigid sphere $S^2(R)$ of radius $R > a$.

**1. (Finite-size scar instability threshold.)** Within the continuum theory of Bowick, Nelson, and Travesset (2000) and Bausch et al. (2003), the elastic strain energy of $12$ isolated five-fold disclinations grows proportionally to the spherical area ($\propto Y R^2$), whereas introducing a grain-boundary scar of neutralizing $5$–$7$ dislocations incurs a core-energy cost growing proportionally to the linear system size ($\propto E_c R/a$). Consequently, above a critical sphere-to-lattice-spacing ratio scaling as $R_c / a \sim \mathrm{const}\cdot (36 E_c / (\pi Y a^2))$ (with $(R/a)_c \approx 5$ in the continuum model cited by Bausch et al. 2003), configurations with grain-boundary scars lower the total energy relative to $12$ isolated disclinations.

**2. (Asymptotic linear scaling of excess dislocations per scar.)** In the large-sphere asymptotic regime $R/a \gg (R/a)_c$, the number of excess dislocations per scar grows linearly with $R/a$, with continuum slope $N_{\mathrm{excess}} \approx 0.41\, R / a$ (Bausch et al. 2003).

## Depends on

- [Disclination screening of Gaussian curvature in curved elastic crystals](disclination-screening-of-gaussian-curvature-in-curved-crystals.md)
- [Euler topological constraint on disclination charges in curved two-dimensional crystals](euler-poincare-disclination-charge-constraint-on-curved-surfaces.md)

## Proof depends on

- [Disclination screening of Gaussian curvature in curved elastic crystals](disclination-screening-of-gaussian-curvature-in-curved-crystals.md)
- [Euler topological constraint on disclination charges in curved two-dimensional crystals](euler-poincare-disclination-charge-constraint-on-curved-surfaces.md)

## Expansion

Expand this spherical-crystal scar result into explicit continuum calculations:

1. **Exact spherical biharmonic Green's function:** Compute the biharmonic kernel $\chi(\beta)$ on $S^2(R)$ as a function of geodesic separation angle $\beta$ and evaluate the elastic energy of $12$ icosahedral five-fold disclinations, $E_I = 0.604\,(\pi Y R^2 / 36) + 12 E_{\mathrm{core}}$ (Bowick–Nelson–Travesset Eq. (41)).
2. **Dislocation-pair insertion criterion:** Compute the first-order energy change $\Delta E(\theta)$ upon inserting a $5$–$7$ dislocation dipole at geodesic distance $R\theta$ from a five-fold disclination and derive the critical ratio $R_c / a \sim \mathrm{const}\cdot(36 E_{\mathrm{core}}/(\pi Y a^2))$ (giving $(R/a)_c \approx 5$ as reported in Bausch et al. 2003).
3. **Grain-boundary scar length and linear dislocation count:** Minimize the continuum scar-energy functional over geodesic scar length $\theta_{\mathrm{scar}}$ and dislocation spacing $\ell_d$ to derive the linear asymptotic slope $N_{\mathrm{excess}} \approx 0.41\, R / a$ (Bausch et al. 2003).

## Sources

- M. J. Bowick, D. R. Nelson, and A. Travesset, "Interacting topological defects on frozen topographies", *Physical Review B* 62 (2000), 8738–8751, Sections I, IV, and V (arXiv:cond-mat/9911379v1, Sections 1, 4, and 5, Eq. (41)), [doi:10.1103/PhysRevB.62.8738](https://doi.org/10.1103/PhysRevB.62.8738).
- A. R. Bausch, M. J. Bowick, A. Cacciuto, A. D. Dinsmore, M. F. Hsu, D. R. Nelson, M. G. Nikolaides, A. Travesset, and D. A. Weitz, "Grain boundary scars and spherical crystallography", *Science* 299 (2003), 1716–1718, [doi:10.1126/science.1081160](https://doi.org/10.1126/science.1081160).
