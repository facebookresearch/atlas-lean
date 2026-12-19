# Garrett–Munk oceanic internal-wave spectrum

The Garrett–Munk model prescribes a separable empirical energy spectrum $E_{\mathrm{GM}}(\omega, m) = E_0 B(\omega) H(m)$ over frequency and vertical wavenumber for the deep-ocean internal gravity-wave continuum, scaling as $\omega^{-2} m^{-2}$ at high $(\omega, m)$ in the GM79 formulation and as $\omega^{-2} m^{-5/2}$ in GM75.

Let $0 < |f| < N$ be the Coriolis and buoyancy frequencies, $E_0 > 0$ a total energy scale, and $m_* > 0$ a vertical bandwidth wavenumber. The **Garrett–Munk energy spectral density** on $(\omega, m) \in (|f|, N) \times (0, \infty)$ is the separable density

$$
E_{\mathrm{GM}}(\omega, m) = E_0 \, B(\omega) \, H(m),
$$

with frequency factor

$$
B(\omega) = \frac{2}{\pi} \frac{|f|}{\omega \sqrt{\omega^2 - f^2}} \qquad \left(\int_{|f|}^\infty B(\omega) \, d\omega = 1\right)
$$

and vertical-wavenumber shape factor (normalized so $\int_0^\infty H(m) \, dm = \int_0^\infty H_{\mathrm{GM75}}(m) \, dm = 1$) given in the GM79 $m^{-2}$-tail model and in the GM75 $m^{-5/2}$-tail model ($t = 5/2$ in $(t - 1)(1 + m/m_*)^{-t} / m_*$) respectively by

$$
H(m) = \frac{2}{\pi} \frac{m_*}{m^2 + m_*^2}, \qquad H_{\mathrm{GM75}}(m) = \frac{3}{2 m_*} \left( 1 + \frac{m}{m_*} \right)^{-5/2}.
$$

## Depends on

- [Internal gravity-wave dispersion relation and orthogonal group velocity](boussinesq-internal-gravity-wave-dispersion.md)

## Proof depends on

None.

## Sources

- C. Garrett and W. Munk, *Space-time scales of internal waves: A progress report*, J. Geophys. Res. 80(3) (1975), 291–297, p. 292, [DOI:10.1029/jc080i003p00291](https://doi.org/10.1029/jc080i003p00291).
- C. Garrett and W. Munk, *Internal waves in the ocean*, Annu. Rev. Fluid Mech. 11 (1979), 339–369, Section 2, [DOI:10.1146/annurev.fl.11.010179.002011](https://doi.org/10.1146/annurev.fl.11.010179.002011).
- Y. V. Lvov, K. L. Polzin, E. G. Tabak, and N. Yokoyama, *Oceanic internal-wave field: Theory of scale-invariant spectra*, J. Phys. Oceanogr. 40(12) (2010), 2605–2623, Section 2, [DOI:10.1175/2010jpo4132.1](https://doi.org/10.1175/2010jpo4132.1).
