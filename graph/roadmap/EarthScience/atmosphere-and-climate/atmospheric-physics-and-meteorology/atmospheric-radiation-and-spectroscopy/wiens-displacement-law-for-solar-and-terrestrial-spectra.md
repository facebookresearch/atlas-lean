# Wien's displacement law in wavelength and frequency form

**Theorem.** For each $T > 0$, Planck's spectral radiance per unit wavelength has a unique maximum at $\lambda_{\max} = hc/(k_B T x_5)$, and per unit frequency at $\nu_{\max} = x_3 k_B T/h$, where $x_n$ is the unique positive root of $(n - x)e^{x} = n$. These peaks separate solar and terrestrial radiation.

Let $h, c, k_B > 0$ be Planck's constant, the speed of light and Boltzmann's constant, and let $T > 0$. The blackbody spectral radiances per unit wavelength and per unit frequency, whose integral over the spectrum followed by cosine-weighted integration over the outgoing hemisphere is the [Stefan–Boltzmann flux](../../stefan-boltzmann-flux-of-a-lambertian-surface/integrated-blackbody-flux-eq.md) $\sigma T^4$, are

$$
B_\lambda(T) = \frac{2hc^2}{\lambda^5}\,\frac{1}{e^{hc/(\lambda k_B T)} - 1}, \qquad B_\nu(T) = \frac{2h\nu^3}{c^2}\,\frac{1}{e^{h\nu/(k_B T)} - 1}, \qquad \lambda, \nu > 0,
$$

related by $B_\lambda\,|d\lambda| = B_\nu\,|d\nu|$ with $\nu = c/\lambda$.

**Statement.** For $n \in \{3, 5\}$ the equation $(n - x)e^{x} = n$ has exactly one positive root $x_n$, with $x_5 = 4.965114\ldots$ and $x_3 = 2.821439\ldots$ (explicitly $x_n = n + W_0(-n e^{-n})$, $W_0$ the principal Lambert function). The map $\lambda \mapsto B_\lambda(T)$ is strictly increasing on $(0, \lambda_{\max}]$ and strictly decreasing on $[\lambda_{\max}, \infty)$, so

$$
\lambda_{\max} T = \frac{hc}{k_B x_5} = 2.897771955\ldots \times 10^{-3}\ \mathrm{m\,K},
$$

and likewise $\nu \mapsto B_\nu(T)$ has its unique maximum at $\nu_{\max} = x_3 k_B T/h$, with $\nu_{\max}/T = 5.878925757\ldots \times 10^{10}\ \mathrm{Hz\,K^{-1}}$; both constants are the CODATA 2022 Wien displacement values, exact in the SI because $h$, $c$ and $k_B$ are defined. The two peaks do not correspond: $c/\nu_{\max} = (x_5/x_3)\,\lambda_{\max} \approx 1.76\,\lambda_{\max}$, because $B_\lambda$ and $B_\nu$ are densities with respect to different variables.

**Proof.** For wavelength substitute $x = hc/(\lambda k_B T)$, a decreasing bijection of $(0, \infty)$; $B_\lambda$ is a positive multiple of $f_5(x) = x^5/(e^x - 1)$. For frequency substitute $x = h\nu/(k_B T)$, an increasing bijection; $B_\nu$ is a positive multiple of $f_3(x) = x^3/(e^x - 1)$. In both cases $f_n'(x) = 0$ exactly when $(n - x)e^x = n$. The function $g_n(x) = (n - x)e^x - n$ has $g_n(0) = 0$ and $g_n'(x) = (n - 1 - x)e^x$, so it rises on $(0, n - 1)$, falls afterwards, and $g_n(n) = -n < 0$: one positive root, in $(n - 1, n)$, with $f_n' > 0$ before it and $f_n' < 0$ after.

For a solar photosphere near $5800\ \mathrm{K}$, $\lambda_{\max} \approx 0.50\ \mu\mathrm{m}$ (visible); for Earth's effective emission temperature near $255\ \mathrm{K}$, $\lambda_{\max} \approx 11.4\ \mu\mathrm{m}$ (thermal infrared). This separation justifies treating shortwave and longwave radiation as distinct bands.

## Depends on

- [Hemispheric integration of Lambertian intensity gives σT⁴](../../stefan-boltzmann-flux-of-a-lambertian-surface/integrated-blackbody-flux-eq.md)

## Proof depends on

None.

## Sources

- G. W. Petty, A First Course in Atmospheric Radiation, 2nd ed., Sundog Publishing (2006), Section 6.1.2
- K. N. Liou, An Introduction to Atmospheric Radiation, 2nd ed., Academic Press (2002), Section 1.2.3, Eqs. (1.2.10)–(1.2.11) (wavelength maximum), [DOI:10.1016/S0074-6142(02)X8015-2](https://doi.org/10.1016/S0074-6142%2802%29X8015-2)
- NIST, CODATA 2022 recommended values, Wien frequency displacement law constant, [physics.nist.gov](https://physics.nist.gov/cgi-bin/cuu/Value?bpwien)
- NIST, CODATA 2022 recommended values, Wien wavelength displacement law constant, [physics.nist.gov](https://physics.nist.gov/cgi-bin/cuu/Value?bwien)
