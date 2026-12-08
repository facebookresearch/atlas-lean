# Garrett–Munk oceanic internal-wave spectrum

The Garrett–Munk model prescribes a separable empirical energy spectrum $E_{\mathrm{GM}}(\omega, m) = E_0 B(\omega) H(m)$ over frequency and vertical wavenumber for the deep-ocean internal gravity-wave continuum, scaling as $\omega^{-2} m^{-2}$ in the high-frequency, high-wavenumber inertial range.

Let $0 < |f| < N$ be the Coriolis and buoyancy frequencies, $E_0 > 0$ a total energy scale, and $m_* > 0$ a vertical bandwidth wavenumber. The **Garrett–Munk energy spectral density** (GM75/GM79 formulation) on $(\omega, m) \in (|f|, N) \times (0, \infty)$ is the separable density

$$
E_{\mathrm{GM}}(\omega, m) = E_0 \, B(\omega) \, H(m),
$$

with frequency and vertical-wavenumber factors

$$
B(\omega) = \frac{2}{\pi} \frac{|f|}{\omega \sqrt{\omega^2 - f^2}}, \qquad H(m) = \frac{2}{\pi} \frac{m_*}{m^2 + m_*^2} \quad \text{(or } H_{\mathrm{GM75}}(m) = \frac{m_*}{(m + m_*)^2}\text{)},
$$

where $\int_{|f|}^\infty B(\omega) \, d\omega = 1$ (so $\int_{|f|}^N B(\omega) \, d\omega = \frac{2}{\pi}\arccos(|f|/N)$, approaching $1$ for $|f| \ll N$) and $\int_0^\infty H(m) \, dm = \int_0^\infty H_{\mathrm{GM75}}(m) \, dm = 1$.

## Remarks

In the hydrostatic, non-rotating asymptotic range $|f| \ll \omega \ll N$ and $m \gg m_*$, the dispersion $\omega \approx N k_h / m$ (with $m = |k_z|$ and Jacobian $|\partial(\omega, m)/\partial(k_h, k_z)| = N/m$) maps $E_{\mathrm{GM}}(\omega, m) \propto \omega^{-2} m^{-2}$ to the three-dimensional energy and wave-action densities $E_{3\mathrm{D}}(k_h, k_z) \propto k_h^{-3} |k_z|^{-1}$ and $n_{\mathrm{GM}}(k_h, k_z) = E_{3\mathrm{D}} / \omega \propto k_h^{-4} |k_z|^0$. Because $\partial_{k_z} n_{\mathrm{GM}} = 0$, the high-wavenumber Garrett–Munk scaling is a zero-flux stationary state of the induced-diffusion Fokker–Planck operator (Lvov, Polzin, Tabak, and Yokoyama 2010, Section 2).

## Depends on

- [Internal gravity-wave dispersion relation and orthogonal group velocity](boussinesq-internal-gravity-wave-dispersion.md)

## Proof depends on

None.

## Sources

- C. Garrett and W. Munk, *Space-time scales of internal waves: A progress report*, J. Geophys. Res. 80(3) (1975), 291–297, [DOI:10.1029/jc080i003p00291](https://doi.org/10.1029/jc080i003p00291).
- C. Garrett and W. Munk, *Internal waves in the ocean*, Annu. Rev. Fluid Mech. 11 (1979), 339–369, Section 2, [DOI:10.1146/annurev.fl.11.010179.002011](https://doi.org/10.1146/annurev.fl.11.010179.002011).
- Y. V. Lvov, K. L. Polzin, E. G. Tabak, and N. Yokoyama, *Oceanic internal-wave field: Theory of scale-invariant spectra*, J. Phys. Oceanogr. 40(12) (2010), 2605–2623, Section 2, [DOI:10.1175/2010jpo4132.1](https://doi.org/10.1175/2010jpo4132.1).
