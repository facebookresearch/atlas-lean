# Acoustic–gravity wave spectral gap and horizontally propagating Lamb wave

Linear waves in an isothermal ideal-gas atmosphere obey $(\omega^2 - \omega_a^2)\omega^2/c_s^2 - (k^2 + m^2)\omega^2 + N^2k^2 = 0$ with acoustic cutoff $\omega_a = c_s/(2H) > N$, so no wave with real vertical wavenumber has frequency between $N$ and $\omega_a$; the vertically evanescent Lamb wave $\omega = c_sk$ with $w = 0$ is an exact mode.

Let an ideal gas with gas constant $R > 0$ and heat-capacity ratio $\gamma \in (1, 2)$ rest in hydrostatic balance at uniform temperature $T_0 > 0$ under gravity $g > 0$, so that density and pressure decay as $e^{-z/H}$ with scale height $H = RT_0/g$. Set

$$
c_s^2 = \gamma RT_0 = \gamma gH, \qquad N^2 = \frac{(\gamma - 1)g}{\gamma H}, \qquad \omega_a = \frac{c_s}{2H}.
$$

Consider the linearized nonrotating inviscid adiabatic compressible equations in the $(x, z)$ plane, and solutions whose velocity perturbations are $e^{z/(2H)}$ times $\mathrm{Re}[(\tilde u, \tilde w)e^{i(kx + mz - \omega t)}]$ with real $k$, real $m$, $(k, m) \ne (0, 0)$, and $\omega \ne 0$. Then:

**Dispersion relation.**

$$
\omega^4 - \omega^2\left[\omega_a^2 + c_s^2(k^2 + m^2)\right] + c_s^2N^2k^2 = 0.
$$

**Cutoff ordering.** $\omega_a > N$, since $\omega_a^2 - N^2 = (g/c_s)^2(1 - \gamma/2)^2 > 0$; the gap closes at $\gamma = 2$.

**Spectral gap.** For real $k$ and $m$, every root satisfies $\omega^2 < N^2$ (gravity branch) or $\omega^2 > \omega_a^2$ (acoustic branch): no wave with real vertical wavenumber has $N \le \lvert\omega\rvert \le \omega_a$.

**Lamb wave.** For $k \ne 0$, the fields $w' \equiv 0$, $\omega = \pm c_sk$, $p' \propto e^{-z/(\gamma H)}\cos(kx - \omega t)$ and $u' \propto e^{(\gamma - 1)z/(\gamma H)}\cos(kx - \omega t)$ with amplitudes linked by $u' = kp'/(\rho_0(z)\,\omega)$, form an exact solution satisfying $w = 0$ at the ground. Its vertical structure corresponds to an imaginary $m$, so it is not covered by the spectral gap, and its frequency may lie in $[N, \omega_a]$. Its kinetic energy density varies as $e^{(\gamma - 2)z/(\gamma H)}$ and so decays with height.

For air ($\gamma = 1.4$) at $T_0 = 250\ \mathrm{K}$, $H \approx 7.3\ \mathrm{km}$, $c_s \approx 317\ \mathrm{m\,s^{-1}}$, and the buoyancy and acoustic cutoff periods are about 321 s and 290 s.

## Depends on

- [Hydrostatic isothermal atmosphere and its scale height](../../../atmosphere-and-climate/isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md)
- [Internal gravity wave dispersion and orthogonality of group and phase velocity](internal-gravity-wave-dispersion-and-orthogonal-group-velocity.md)
- [Speed of sound in an ideal gas](../../../../Physics/waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md)

## Proof depends on

- [Hydrostatic isothermal atmosphere and its scale height](../../../atmosphere-and-climate/isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md)
- [Speed of sound in an ideal gas](../../../../Physics/waves-and-acoustics/sound-in-gases/speed-of-sound-in-an-ideal-gas.md)

## Expansion

For the spectral gap, let $P(s) = s^2 - s(\omega_a^2 + c_s^2K^2) + c_s^2N^2k^2$ with $K^2 = k^2 + m^2 > 0$. Then $P(N^2) = N^2(N^2 - \omega_a^2) - N^2c_s^2m^2 < 0$ and $P(\omega_a^2) = -c_s^2(\omega_a^2K^2 - N^2k^2) < 0$, and $P$ is convex, so $P < 0$ on $[N^2, \omega_a^2]$. For the Lamb wave, $w' = 0$ reduces the equations to $\rho_0u'_t = -p'_x$, $\rho'_t + \rho_0u'_x = 0$, $p' = c_s^2\rho'$ and $p'_z = -g\rho'$; the first three give $\omega^2 = c_s^2k^2$, and the last gives the vertical profile of $p'$.

## Sources

- A. E. Gill, Atmosphere–Ocean Dynamics, Academic Press (1982), Section 6.14, [DOI:10.1016/S0074-6142(08)60031-5](https://doi.org/10.1016/S0074-6142(08)60031-5)
- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 7.8, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
- D. G. Andrews, J. R. Holton, and C. B. Leovy, Middle Atmosphere Dynamics, Academic Press (1987), Section 4.4 (background on the Lamb wave)
