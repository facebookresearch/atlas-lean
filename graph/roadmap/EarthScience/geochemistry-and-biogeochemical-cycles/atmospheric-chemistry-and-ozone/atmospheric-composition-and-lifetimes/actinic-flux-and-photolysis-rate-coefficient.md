# Actinic flux and first-order atmospheric photolysis rate coefficient

The spectral actinic flux $F_\lambda$ is the spectral radiance integrated over all $4\pi$ steradians of directions with no cosine weighting, and the photolysis frequency $J_X = \int \sigma_X(\lambda)\phi_X(\lambda)F_\lambda\,d\lambda$ is the first-order rate coefficient for photodissociation of a molecule $X$.

Let $I_\lambda(\mathbf{r}, \hat{\Omega}) \ge 0$ be the spectral radiance at the point $\mathbf{r}$ travelling in the unit direction $\hat{\Omega}$, in photons $\mathrm{m}^{-2}\,\mathrm{s}^{-1}\,\mathrm{sr}^{-1}\,\mathrm{nm}^{-1}$.

**Definition.** The *spectral actinic flux* is

$$
F_\lambda(\mathbf{r}) = \int_{4\pi} I_\lambda(\mathbf{r}, \hat{\Omega})\, d\Omega,
$$

the photon flux incident on a small sphere per unit cross-sectional area. It differs from the net vertical irradiance $E_\lambda = \int_{4\pi} I_\lambda\, \hat{\Omega}\cdot\hat{z}\, d\Omega$, where $\hat{z}$ is the upward vertical unit vector, which weights each direction by the cosine of its angle with $\hat{z}$ and counts upward- and downward-travelling beams with opposite signs; a molecule absorbs a photon at the same rate whatever direction the photon arrives from. For an isotropic radiance $I$ over the full sphere, $F = 4\pi I$, while the signed net irradiance is zero and the magnitude of the downwelling irradiance on a horizontal surface is $\pi I$.

Let $\sigma_X(\lambda, T) \ge 0$ be the absorption cross section of $X$ (in $\mathrm{m}^2$ per molecule) and $\phi_X(\lambda, T) \in [0, 1]$ the quantum yield of the photodissociation channel considered, at temperature $T > 0$. The *photolysis frequency*, or photolysis rate coefficient, of that channel is

$$
J_X = \int_{\lambda_1}^{\lambda_2} \sigma_X(\lambda, T)\, \phi_X(\lambda, T)\, F_\lambda\, d\lambda \quad (\mathrm{s}^{-1}),
$$

taken over the finite wavelength interval $\lambda_1 \le \lambda \le \lambda_2$ outside which $\sigma_X \phi_X$ vanishes, and defined whenever this integral is finite. The photolysis term in a rate equation is $d[X]/dt = -J_X [X]$, and $1/J_X$ is the photolytic lifetime of $X$ when $J_X > 0$.

**Direct-beam attenuation.** In a plane-parallel atmosphere that absorbs but does not scatter, lit by the Sun at zenith angle $\theta_0$ with $0 \le \theta_0 < \pi/2$, set $\mu_0 = \cos\theta_0 > 0$ and let $\tau_\lambda(z) \ge 0$ be the vertical optical depth from the top of the atmosphere down to height $z$. The direct solar beam contributes

$$
F_\lambda^{\mathrm{dir}}(z) = F_\lambda^{\mathrm{TOA}} \exp\left(-\frac{\tau_\lambda(z)}{\mu_0}\right)
$$

to the actinic flux, where $F_\lambda^{\mathrm{TOA}}$ is the extraterrestrial solar spectral photon flux through a surface normal to the beam. A collimated beam contributes its full normal flux to $F_\lambda$, so no factor $\mu_0$ multiplies it, whereas the same beam delivers a downwelling horizontal irradiance of magnitude $\mu_0F_\lambda^{\mathrm{dir}}$, that is, a contribution $-\mu_0F_\lambda^{\mathrm{dir}}$ to the signed $E_\lambda$: at $\mu_0 = 1/2$, a beam-normal photon flux of $100$ units gives a downwelling irradiance of magnitude $50$ (a contribution of $-50$ to $E_\lambda$) but an actinic flux of $100$. In a real atmosphere, scattered and surface-reflected radiation add further nonnegative contributions, which is why the near-surface actinic flux over snow or above bright cloud can exceed the incident beam; the purely absorbing model supplies none of these. With the Sun below the horizon ($\theta_0 \ge \pi/2$) this model sets the direct term to zero, and any twilight photolysis comes from scattered light outside the model.

## Depends on

- [Optical depth of an absorbing layer](../../../atmosphere-and-climate/optical-depth-and-transmission/optical-depth.md)

## Proof depends on

None.

## Sources

- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Sections 4.3–4.5
- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 9.3; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
