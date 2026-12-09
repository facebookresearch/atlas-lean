# Fresnel equations and energy conservation for parallel polarization

For a plane wave polarized in the plane of incidence ($p$-polarization) crossing a flat lossless nonmagnetic dielectric interface without total internal reflection, continuity of tangential $E$ and $H$ yields $r_p$, $t_p = \frac{2n_1\cos\theta_1}{n_2\cos\theta_1 + n_1\cos\theta_2}$, and energy conservation $|r_p|^2 + \frac{n_2\cos\theta_2}{n_1\cos\theta_1}|t_p|^2 = 1$.

**Theorem.** Let the half-space $x < 0$ have real refractive index $n_1 > 0$ and $x > 0$ have index $n_2 > 0$ (lossless nonmagnetic media, $\mu = \mu_0$). Consider an incident time-harmonic plane wave at incidence angle $\theta_1 \in [0, \pi/2)$ with magnetic field perpendicular to the plane of incidence ($\mathbf{H} \parallel \hat{\mathbf{z}}$, electric field in the $(x, y)$ plane of incidence, **$p$-polarization** or TM wave), assuming $n_1\sin\theta_1 < n_2$ so that Snell's law $n_2\sin\theta_2 = n_1\sin\theta_1$ determines a real transmission angle $\theta_2 \in [0, \pi/2)$ with $\cos\theta_1 > 0$ and $\cos\theta_2 > 0$.

**1. Parallel-polarization Fresnel amplitudes.** Continuity of tangential electric field $E_y$ and tangential magnetic field $H_z$ across $x = 0$ uniquely determines the reflection and transmission amplitude ratios $r_p = E_0'/E_0$ and $t_p = E_0''/E_0$ (with the positive-normal-projection convention where $r_p = (n_2 - n_1)/(n_2 + n_1)$ at $\theta_1 = 0$):

$$
r_p = \frac{n_2\cos\theta_1 - n_1\cos\theta_2}{n_2\cos\theta_1 + n_1\cos\theta_2}, \qquad t_p = \frac{2 n_1\cos\theta_1}{n_2\cos\theta_1 + n_1\cos\theta_2}.
$$

**2. Poynting energy balance and Brewster total transmission.** Define the power reflectance $R_p = |r_p|^2$ and power transmittance $T_p = \frac{n_2\cos\theta_2}{n_1\cos\theta_1}|t_p|^2$. Then

$$
R_p + T_p = |r_p|^2 + \frac{n_2\cos\theta_2}{n_1\cos\theta_1}|t_p|^2 = 1.
$$

At Brewster's angle ($\tan\theta_1 = n_2/n_1$, where $n_2\cos\theta_1 = n_1\cos\theta_2$ and $r_p = 0$), the transmitted electric-field amplitude is $t_p = n_1/n_2$ and the power transmittance is identically $T_p = 1$.

## Context

Completes the planar dielectric Fresnel theory alongside the perpendicular-polarization ($s$-pol) derivation and Brewster-angle zero-reflection characterization.

## Depends on

- [Snell's law and the Fresnel equations for perpendicular polarization](../electromagnetic-waves-in-matter/fresnel-equations-for-perpendicular-polarization.md)
- [Brewster's angle and Fresnel reflection](../../waves-and-acoustics/radiation-scattering-and-refraction/brewster-angle-and-fresnel-reflection.md)

## Proof depends on

- [Brewster's angle and Fresnel reflection](../../waves-and-acoustics/radiation-scattering-and-refraction/brewster-angle-and-fresnel-reflection.md)

## Expansion

Matching $E_y$ gives $(E_0 - E_0')\cos\theta_1 = E_0''\cos\theta_2$, and matching $H_z \propto n E$ gives $n_1(E_0 + E_0') = n_2 E_0''$. Solving this $2\times 2$ linear system with strictly positive denominator $D = n_2\cos\theta_1 + n_1\cos\theta_2 > 0$ yields $r_p$ and $t_p$. The algebraic identity $(a - b)^2 + 4ab = (a + b)^2$ with $a = n_2\cos\theta_1$ and $b = n_1\cos\theta_2$ gives $R_p + T_p = 1$. At $\tan\theta_1 = n_2/n_1$, $\cos\theta_2 = \sin\theta_1 = (n_2/n_1)\cos\theta_1$, so $t_p = n_1/n_2$ and $T_p = 1$.

## Sources

- J. D. Jackson, *Classical Electrodynamics*, 3rd ed. (Wiley, 1999), Section 7.3, Eqs. (7.39)–(7.42), pp. 305–307.
- M. Born and E. Wolf, *Principles of Optics*, 7th ed. (Cambridge University Press, 1999), Sections 1.5.2–1.5.3, [doi.org](https://doi.org/10.1017/CBO9781139644181).
