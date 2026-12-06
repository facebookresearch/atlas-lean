# Mie multipole scattering theory for a homogeneous dielectric sphere

Exact plane-wave electromagnetic scattering by a homogeneous sphere of arbitrary size parameter $x = ka > 0$ and relative refractive index $m$ decomposes into vector spherical harmonic partial waves with Mie coefficients $a_n, b_n$, giving exact extinction and scattering cross sections that recover Rayleigh scattering as $x \to 0$ when $n m^2 + n + 1 \ne 0$ for every $n \ge 1$.

**Theorem (Lorenz–Mie).** Consider a homogeneous nonmagnetic sphere of radius $a > 0$ and complex refractive index $m = \sqrt{\varepsilon_r}$ ($\operatorname{Im} m \ge 0$, $m \ne 0$) in vacuum illuminated by a monochromatic plane wave of wavenumber $k > 0$ and size parameter $x = ka > 0$. Define the Riccati–Bessel functions $\psi_n(z) = z j_n(z)$ and $\xi_n(z) = z h_n^{(1)}(z)$ ($n \ge 1$), where $j_n$ and $h_n^{(1)}$ are the spherical Bessel and Hankel functions of the first kind.

Expanding the incident, internal, and outgoing scattered fields in orthogonal vector spherical harmonics $\mathbf{M}_{o/e,1n}, \mathbf{N}_{o/e,1n}$ and enforcing tangential continuity of $\mathbf{E}$ and $\mathbf{H}$ on $r = a$ uniquely determines the electric and magnetic **Mie scattering coefficients** ($n \ge 1$):

$$
a_n = \frac{m\psi_n(mx)\psi_n'(x) - \psi_n(x)\psi_n'(mx)}{m\psi_n(mx)\xi_n'(x) - \xi_n(x)\psi_n'(mx)}, \qquad b_n = \frac{\psi_n(mx)\psi_n'(x) - m\psi_n(x)\psi_n'(mx)}{\psi_n(mx)\xi_n'(x) - m\xi_n(x)\psi_n'(mx)}.
$$

The exact total extinction and scattering cross sections are given by the convergent partial-wave series

$$
\sigma_{\mathrm{ext}} = \frac{2\pi}{k^2}\sum_{n=1}^{\infty} (2n + 1)\operatorname{Re}(a_n + b_n), \qquad \sigma_{\mathrm{sca}} = \frac{2\pi}{k^2}\sum_{n=1}^{\infty} (2n + 1)\big(|a_n|^2 + |b_n|^2\big).
$$

As $x \to 0^+$ at fixed $m$ with $n m^2 + n + 1 \ne 0$ for every $n \ge 1$ (that is, $\varepsilon_r \notin \{-2, -3/2, -4/3, \dots\}$), the electric dipole term $a_1 = -i\frac{2}{3}x^3\frac{m^2 - 1}{m^2 + 2} + O(x^5)$ dominates all other multipoles ($b_1 = O(x^5)$, $a_n = O(x^{2n+1})$), recovering the quasistatic Rayleigh cross section $\sigma_{\mathrm{Ray}}$.

## Context

Umbrella graduate scattering theorem extending dipole Rayleigh scattering to arbitrary particle size $ka$, capturing whispering-gallery resonances and the geometric-optics extinction paradox $\sigma_{\mathrm{ext}} \to 2\pi a^2$ as $ka \to \infty$.

## Depends on

- [Optical theorem for time-harmonic wave scattering](optical-theorem-for-wave-scattering.md)
- [Rayleigh scattering cross section of a small dielectric sphere](rayleigh-scattering-by-a-small-dielectric-sphere.md)

## Proof depends on

- [Optical theorem for time-harmonic wave scattering](optical-theorem-for-wave-scattering.md)
- [Rayleigh scattering cross section of a small dielectric sphere](rayleigh-scattering-by-a-small-dielectric-sphere.md)

## Expansion

Decompose this umbrella node into four intermediate stages: (1) definition and orthogonality of the vector spherical harmonics $\mathbf{M}_{mn}, \mathbf{N}_{mn}$ solving the vector Helmholtz equation in spherical coordinates; (2) the plane-wave expansion in vector spherical harmonics with Riccati–Bessel radial functions; (3) matching tangential field components at $r = a$ to derive $a_n, b_n$ and prove nonvanishing denominators for $\operatorname{Im} m \ge 0$, $x > 0$; and (4) integrating Poynting flux over the far-field sphere to derive the $\sigma_{\mathrm{sca}}$ and $\sigma_{\mathrm{ext}}$ series and their $x \to 0$ Rayleigh asymptotics.

## Sources

- G. Mie, "Beiträge zur Optik trüber Medien, speziell kolloidaler Metallösungen", *Annalen der Physik* 330, 377–445 (1908), [doi.org](https://doi.org/10.1002/andp.19083300302).
- C. F. Bohren and D. R. Huffman, *Absorption and Scattering of Light by Small Particles* (Wiley, 1983), Chapter 4, Sections 4.3–4.4, [doi.org](https://doi.org/10.1002/9783527618156).
- M. Born and E. Wolf, *Principles of Optics*, 7th ed. (Cambridge University Press, 1999), Section 14.5, [doi.org](https://doi.org/10.1017/CBO9781139644181).
