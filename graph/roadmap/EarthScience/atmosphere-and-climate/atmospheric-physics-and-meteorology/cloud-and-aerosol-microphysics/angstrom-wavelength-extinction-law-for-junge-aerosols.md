# Ångström wavelength extinction law for a scale-free Junge aerosol column

**Theorem.** For a scale-free column Junge distribution $n_{\mathrm{col}}(r) = C_{\mathrm{col}}\,r^{-(\nu+1)}$ of spheres sharing one wavelength-independent relative refractive index, the optical depth at every $\lambda > 0$ is $\pi C_{\mathrm{col}}(\lambda/(2\pi))^{2-\nu} J_\nu$ whenever $J_\nu$ is finite and positive, so the Ångström exponent is $\nu - 2$.

Let $n_{\mathrm{col}}(r) = C_{\mathrm{col}}\,r^{-(\nu+1)}$ on $(0, \infty)$ be a scale-free column [Junge distribution](aerosol-size-distributions-lognormal-and-junge.md) with $C_{\mathrm{col}} > 0$ and $\nu > 0$. Let all particles be homogeneous spheres with a common relative refractive index that does not depend on wavelength, so a single extinction efficiency function $Q_{\mathrm{ext}}(x) \ge 0$, locally integrable on $(0, \infty)$, applies to the whole population as a function of the size parameter $x = 2\pi r/\lambda$. The extinction [optical depth](../../optical-depth-and-transmission/optical-depth.md) at wavelength $\lambda > 0$ is

$$
\tau(\lambda) = \int_0^\infty \pi r^2\,Q_{\mathrm{ext}}\!\left(\frac{2\pi r}{\lambda}\right) n_{\mathrm{col}}(r)\,dr,
$$

and, where $\tau > 0$, the Ångström exponent is $\alpha = -d\ln\tau/d\ln\lambda$.

**Statement.** Suppose $J_\nu = \int_0^\infty x^{1-\nu}Q_{\mathrm{ext}}(x)\,dx$ is finite and positive. Then for every $\lambda > 0$

$$
\tau(\lambda) = \pi C_{\mathrm{col}}\left(\frac{\lambda}{2\pi}\right)^{2-\nu} J_\nu > 0, \qquad \alpha = \nu - 2 .
$$

If $J_\nu = 0$, as for index-matched spheres with $Q_{\mathrm{ext}} \equiv 0$, then $\tau \equiv 0$ and no exponent is defined.

**Convergence.** Sufficient conditions: if $Q_{\mathrm{ext}}(x) = O(x^4)$ as $x \to 0$ and $Q_{\mathrm{ext}}$ is bounded, then $J_\nu$ is finite for $2 < \nu < 6$. For nonabsorbing spheres with nonzero refractive-index contrast, the [Rayleigh small-sphere cross section](../../../../Physics/fields-electromagnetism/causality-and-dispersion-relations/rayleigh-scattering-by-a-small-dielectric-sphere.md) gives the small-particle asymptotics $Q_{\mathrm{ext}}(x) \sim c\,x^4$ with $c > 0$ as $x \to 0$, and the separate large-particle limit of Mie theory, the geometric-optics extinction paradox, gives $Q_{\mathrm{ext}} \to 2$ as $x \to \infty$; with both two-sided limits $J_\nu$ is finite exactly when $2 < \nu < 6$. Upper bounds alone do not prove divergence at the endpoints.

**Proof.** Substitute $r = \lambda x/(2\pi)$: $\pi r^2 n_{\mathrm{col}}(r)\,dr = \pi C_{\mathrm{col}}(\lambda/(2\pi))^{2-\nu}x^{1-\nu}\,dx$, and $Q_{\mathrm{ext}}$ depends on $x$ only. For convergence, the integrand is $O(x^{5-\nu})$ near $0$ and $O(x^{1-\nu})$ near $\infty$; with the two-sided limits it is comparable to these powers, which diverge for $\nu \ge 6$ near $0$ and $\nu \le 2$ near $\infty$.

With finite cutoff radii $r_1 < r_2$ the dimensionless integral runs from $2\pi r_1/\lambda$ to $2\pi r_2/\lambda$, so the exponent is generally not constant in $\lambda$; the exact power law belongs to the scale-free model. Junge's typical $\nu \approx 3$ gives $\alpha \approx 1$.

## Depends on

- [Optical depth of an absorbing layer](../../optical-depth-and-transmission/optical-depth.md)
- [Log-normal and Junge power-law aerosol size distributions](aerosol-size-distributions-lognormal-and-junge.md)
- [Rayleigh scattering cross section of a small dielectric sphere](../../../../Physics/fields-electromagnetism/causality-and-dispersion-relations/rayleigh-scattering-by-a-small-dielectric-sphere.md)

## Proof depends on

- [Log-normal and Junge power-law aerosol size distributions](aerosol-size-distributions-lognormal-and-junge.md)
- [Rayleigh scattering cross section of a small dielectric sphere](../../../../Physics/fields-electromagnetism/causality-and-dispersion-relations/rayleigh-scattering-by-a-small-dielectric-sphere.md)

## Sources

- G. W. Petty, A First Course in Atmospheric Radiation, 2nd ed., Sundog Publishing (2006), Sections 12.2–12.4 (large-particle extinction limit in Section 12.3.1)
- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Sections 15.1 and 15.3
- H. R. Pruppacher and J. D. Klett, Microphysics of Clouds and Precipitation, 2nd ed., Springer (2010), Section 8.2.9, [DOI:10.1007/978-0-306-48100-0](https://doi.org/10.1007/978-0-306-48100-0)
