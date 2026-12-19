# Lorentz pressure-broadened and Voigt molecular absorption line profiles

The Lorentz profile $f_L(\nu - \nu_0) = (\alpha_L/\pi)/((\nu - \nu_0)^2 + \alpha_L^2)$ is defined as the normalized shape of a collision-broadened line with half-width $\alpha_L(p, T) > 0$, and the Voigt profile is defined as its convolution with the Gaussian Doppler profile.

**Lorentz profile.** For a line centre $\nu_0 > 0$ and half-width at half-maximum $\alpha_L > 0$, define

$$
f_L(x) = \frac{\alpha_L/\pi}{x^2 + \alpha_L^2}, \qquad x = \nu - \nu_0 \in \mathbb{R}.
$$

It is positive and even, with $\int_{\mathbb{R}} f_L\,dx = 1$ and $f_L(\pm\alpha_L) = f_L(0)/2$. The absorption coefficient of the line is $k_\nu = S f_L(\nu - \nu_0)$ for a line strength $S > 0$.

**Pressure and temperature dependence.** The collisional width is defined through the collision rate, proportional to number density times mean relative speed. For an ideal gas with number density $p/(k_B T)$, mean speed proportional to $\sqrt{T}$ and a temperature-independent effective collision cross section, this gives

$$
\alpha_L(p, T) = \alpha_{L0}\,\frac{p}{p_0}\left(\frac{T_0}{T}\right)^{n}, \qquad n = \tfrac12,
$$

for $p > 0$, with $\alpha_{L0} > 0$ the width at reference pressure $p_0 > 0$ and temperature $T_0 > 0$; empirical exponents are fitted line by line.

**Doppler profile.** The [Doppler profile](../../../../Physics/quantities-and-measurement/spectral-and-diffraction-observables/doppler-broadened-line-profile.md) enters only as the convolution kernel, written with the $1/e$ half-width $\alpha_D = \sqrt{2}\,\sigma_\nu$, where $\sigma_\nu$ is the standard deviation of the Doppler shift:

$$
f_D(y) = \frac{1}{\alpha_D\sqrt{\pi}}\exp\!\left(-\frac{y^2}{\alpha_D^2}\right).
$$

**Voigt profile.** When collisions and thermal motion act independently, the line shape is defined as

$$
f_V(x) = \int_{\mathbb{R}} f_L(x - y)\,f_D(y)\,dy,
$$

positive, even and normalized; it reduces to $f_L$ as $\alpha_D \to 0$ and to $f_D$ as $\alpha_L \to 0$. Far from line centre its wings are Lorentzian: $\pi x^2 f_V(x)/\alpha_L \to 1$ as $|x| \to \infty$. To see this, split the integral at $|y| = |x|/2$. On $|y| \le |x|/2$, $\pi x^2 f_L(x - y)/\alpha_L = x^2/((x - y)^2 + \alpha_L^2)$ is bounded by $4$ and tends to $1$ pointwise, so dominated convergence gives the limit $1$; on $|y| > |x|/2$ the bound $\pi x^2 f_L/\alpha_L \le x^2/\alpha_L^2$ times the Gaussian tail mass, of order $e^{-x^2/(4\alpha_D^2)}$, tends to $0$. Because $\alpha_L$ scales with pressure and $\alpha_D$ does not, collisional broadening dominates in the lower atmosphere and Doppler broadening near line centre at low pressure.

## Depends on

- [Doppler-broadened line profile](../../../../Physics/quantities-and-measurement/spectral-and-diffraction-observables/doppler-broadened-line-profile.md)

## Proof depends on

None.

## Sources

- R. M. Goody and Y. L. Yung, Atmospheric Radiation: Theoretical Basis, 2nd ed., Oxford University Press (1989), Sections 3.3.2 and 3.3.6, [DOI:10.1093/oso/9780195051346.001.0001](https://doi.org/10.1093/oso/9780195051346.001.0001)
- K. N. Liou, An Introduction to Atmospheric Radiation, 2nd ed., Academic Press (2002), Sections 1.3.2.1–1.3.2.3, [DOI:10.1016/S0074-6142(02)X8015-2](https://doi.org/10.1016/S0074-6142%2802%29X8015-2)
