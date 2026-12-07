# Rayleigh scattering cross section of a small dielectric sphere

A homogeneous nonmagnetic dielectric sphere of radius $a > 0$ and relative permittivity $\varepsilon_r \ne -2$ in the quasistatic limit ($ka \ll 1$) scatters as an induced electric dipole with total Rayleigh cross section proportional to $k^4 a^6 |(\varepsilon_r - 1)/(\varepsilon_r + 2)|^2$.

**Theorem.** Consider a homogeneous nonmagnetic dielectric sphere of radius $a > 0$ and complex relative permittivity $\varepsilon_r \in \mathbb{C} \setminus \{-2\}$ embedded in vacuum ($\varepsilon_0, \mu_0, c > 0$), illuminated by a monochromatic plane wave of angular frequency $\omega > 0$, wavenumber $k = \omega/c > 0$, and electric-field amplitude $\mathbf{E}_0 \ne \mathbf{0}$ in the **quasistatic Rayleigh regime** ($ka \ll 1$ and $|\sqrt{\varepsilon_r}|ka \ll 1$).

**1. Quasistatic induced electric dipole.** Solving Laplace's equation inside and outside the sphere under uniform external field $\mathbf{E}_0$ yields a uniform internal field $\mathbf{E}_{\mathrm{in}} = \frac{3}{\varepsilon_r + 2}\mathbf{E}_0$ and total induced electric dipole moment

$$
\mathbf{p} = 4\pi\varepsilon_0 a^3\,\frac{\varepsilon_r - 1}{\varepsilon_r + 2}\,\mathbf{E}_0.
$$

**2. Differential and total Rayleigh scattering cross sections.** Evaluating the time-averaged dipole radiation power of $\mathbf{p}e^{-i\omega t}$ divided by the incident plane-wave intensity $I_{\mathrm{inc}} = \frac{1}{2}\varepsilon_0 c |\mathbf{E}_0|^2$ gives, for unpolarized light scattered through angle $\theta$,

$$
\frac{d\sigma_{\mathrm{unpol}}}{d\Omega} = \frac{1}{2}k^4 a^6\left|\frac{\varepsilon_r - 1}{\varepsilon_r + 2}\right|^2(1 + \cos^2\theta), \qquad \sigma_{\mathrm{Ray}} = \frac{8\pi}{3}k^4 a^6\left|\frac{\varepsilon_r - 1}{\varepsilon_r + 2}\right|^2,
$$

showing the $\lambda^{-4}$ ($\omega^4$) frequency scaling and $a^6$ volume-squared dependence of small-particle scattering.

## Context

Dielectric-continuum counterpart to bound-charge oscillator scattering, connecting the Clausius–Mossotti polarizability of a sphere to Larmor dipole radiation and providing the $ka \to 0$ limit of exact Mie scattering.

## Depends on

- [The Clausius–Mossotti relation](../dielectrics/clausius-mossotti-relation.md)
- [Larmor power and radiation damping of a bound charge](../../waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md)

## Proof depends on

- [The Clausius–Mossotti relation](../dielectrics/clausius-mossotti-relation.md)
- [Larmor power and radiation damping of a bound charge](../../waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md)

## Expansion

Match the interior dipolar potential $-E_{\mathrm{in}} r\cos\theta$ and exterior potential $(-E_0 r + p/(4\pi\varepsilon_0 r^2))\cos\theta$ at $r = a$ using continuity of $\Phi$ and $\varepsilon\partial_r\Phi$ (requiring $\varepsilon_r \ne -2$) to obtain the induced dipole $\mathbf{p}$. Dividing the harmonic Larmor power $\langle P\rangle = \omega^4|\mathbf{p}|^2/(12\pi\varepsilon_0 c^3)$ by $I_{\mathrm{inc}} = \frac{1}{2}\varepsilon_0 c|\mathbf{E}_0|^2$ yields $\sigma_{\mathrm{Ray}}$ directly.

## Sources

- J. D. Jackson, *Classical Electrodynamics*, 3rd ed. (Wiley, 1999), Section 10.1, Eqs. (10.12)–(10.17), pp. 458–461.
- C. F. Bohren and D. R. Huffman, *Absorption and Scattering of Light by Small Particles* (Wiley, 1983), Chapter 5, Section 5.2, [doi.org](https://doi.org/10.1002/9783527618156).
