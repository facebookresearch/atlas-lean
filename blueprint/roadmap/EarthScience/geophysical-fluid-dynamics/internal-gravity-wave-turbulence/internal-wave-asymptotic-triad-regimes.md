# Asymptotic triad regimes of oceanic internal waves (ES, PSI, ID)

In the scale-separated limits of the oceanic internal-wave kinetic equation, McComas and Bretherton classify three dominant triad classes—elastic scattering, parametric subharmonic instability, and induced diffusion—controlling vertical symmetry, subharmonic decay, and vertical-wavenumber diffusion.

Consider resonant triads for the rotating Boussinesq dispersion $\omega(k) = \sqrt{(N^2|k_h|^2 + f^2 k_z^2)/|k|^2}$ with $0 < |f| < N$. The three canonical **scale-separated triad regimes** of McComas and Bretherton (1977) are:

1. **Elastic scattering (ES):** A triad $(k_2, k_3, k_1) \in \mathcal{R}_3(\omega)$ (so $k_1 = k_2 + k_3$ and $\omega_1 = \omega_2 + \omega_3$) in which two high-frequency waves have nearly equal horizontal wavevectors $k_{1,h} \approx k_{2,h}$ and nearly opposite vertical wavenumbers $k_{2,z} \approx -k_{1,z}$ ($\omega_1 \approx \omega_2 \gg |f|$), while the third wave is a low-frequency near-inertial shear mode with $|k_{3,h}| \ll |k_{1,h}|$, $k_{3,z} \approx 2 k_{1,z}$, and $\omega_3 = \omega_1 - \omega_2 \approx |f|$.
2. **Parametric subharmonic instability (PSI):** A triad $(k_1, k_2, k_3) \in \mathcal{R}_3(\omega)$ (so $k_1 + k_2 = k_3$ and $\omega_1 + \omega_2 = \omega_3$) in which a low-wavenumber pump wave $(k_3, \omega_3)$ decays into two high-wavenumber daughters with nearly opposite wavevectors $k_1 \approx -k_2$ ($|k_1|, |k_2| \gg |k_3|$) and nearly half frequency $\omega_1 \approx \omega_2 \approx \omega_3 / 2$.
3. **Induced diffusion (ID):** A triad $(k_2, k_3, k_1) \in \mathcal{R}_3(\omega)$ (so $k_1 = k_2 + k_3$ and $\omega_1 = \omega_2 + \omega_3$) in which two high-frequency, high-wavenumber waves have nearly identical wavevectors $k_1 \approx k_2$ ($\omega_1 \approx \omega_2 \gg |f|$) and interact with a low-frequency, low-wavenumber near-inertial shear wave satisfying $\omega_3 \ll \omega_1$ and $|k_3| \ll |k_1|$.

## Remarks

In the scale-separated induced-diffusion limit, McComas and Bretherton (1977, Section 5) show formally that the three-wave collision integral reduces to a Fokker–Planck diffusion equation $\partial_t n = \partial_{k_z}(D(k_h, k_z) \partial_{k_z} n)$ in vertical wavenumber $k_z$, while elastic scattering drives upward- and downward-propagating spectra toward vertical symmetry.

## Depends on

- [Internal gravity-wave dispersion relation and orthogonal group velocity](boussinesq-internal-gravity-wave-dispersion.md)
- [Three-wave and four-wave resonant manifolds](../../../Physics/waves-and-acoustics/weak-wave-turbulence/three-wave-and-four-wave-resonant-manifolds.md)
- [Three-wave kinetic equation](../../../Physics/waves-and-acoustics/weak-wave-turbulence/three-wave-kinetic-equation.md)

## Proof depends on

None.

## Sources

- C. H. McComas and F. P. Bretherton, *Resonant interaction of oceanic internal waves*, J. Geophys. Res. 82(9) (1977), 1397–1412, Sections 2–5, [DOI:10.1029/jc082i009p01397](https://doi.org/10.1029/jc082i009p01397).
- P. Müller, G. Holloway, F. Henyey, and N. Pomphrey, *Nonlinear interactions among internal gravity waves*, Rev. Geophys. 24(3) (1986), 493–536, Section 4, [DOI:10.1029/rg024i003p00493](https://doi.org/10.1029/rg024i003p00493).
