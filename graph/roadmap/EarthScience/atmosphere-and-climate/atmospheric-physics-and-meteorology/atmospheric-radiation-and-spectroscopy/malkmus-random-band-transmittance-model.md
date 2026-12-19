# Malkmus random band transmittance model

**Theorem.** For Lorentz lines forming a marked Poisson random measure with strength intensity $\kappa_0 S^{-1}e^{-S/S_M}$, the mean band transmittance is $\bar{\mathcal{T}}(m) = \exp(-A(\sqrt{1 + b m} - 1))$ with $A = 2\pi\alpha_L\bar{k}/S_M$ and $b = S_M/(\pi\alpha_L)$, where $\bar{k} = \kappa_0 S_M$ is the mean absorption coefficient.

**Model.** Let $\alpha_L > 0$, $\kappa_0 > 0$ and $S_M > 0$. Let $\Pi$ be a Poisson random measure on $\mathbb{R} \times (0, \infty)$, its points $(\nu_i, S_i)$ being line centres and strengths, with intensity

$$
\Lambda(d\nu\,dS) = \kappa_0\,S^{-1}e^{-S/S_M}\,d\nu\,dS .
$$

Since $\int_0^1 S^{-1}e^{-S/S_M}\,dS = \infty$, every frequency interval of positive length contains infinitely many arbitrarily weak lines almost surely; nevertheless the expected optical depth at a frequency for absorber amount $m > 0$ is finite, $m\int_{\mathbb{R}}\int_0^\infty S f_L(x)\,\Lambda(dx\,dS) = m\kappa_0 S_M = m\bar{k}$. Every line has the [Lorentz profile](lorentz-pressure-broadening-and-voigt-line-profile.md) $f_L$ with half-width $\alpha_L$, and the monochromatic [optical depth](../../optical-depth-and-transmission/optical-depth.md) at $\nu$ is $\tau(\nu) = m\sum_i S_i f_L(\nu - \nu_i)$.

**Statement.** For every frequency $\nu$ and $m \ge 0$,

$$
\bar{\mathcal{T}}(m) = \mathbb{E}\,e^{-\tau(\nu)} = \exp\!\left(-A\left(\sqrt{1 + b m} - 1\right)\right).
$$

As $m \to 0^{+}$, $-\ln\bar{\mathcal{T}} = \bar{k} m + O(m^2)$, the weak-line law. As $m \to \infty$, $-\ln\bar{\mathcal{T}} \sim A\sqrt{b m} = 2\bar{k}\sqrt{\pi\alpha_L m/S_M}$; more precisely $\bar{\mathcal{T}}(m)\,e^{A\sqrt{bm}} \to e^{A}$, so $\bar{\mathcal{T}} \sim \exp(A - A\sqrt{bm})$.

**Proof.** The Laplace functional of a Poisson random measure gives $-\ln\mathbb{E}\,e^{-\tau(\nu)} = \int\!\!\int (1 - e^{-m S f_L(\nu - x)})\,\Lambda(dx\,dS)$, finite because $1 - e^{-y} \le y$ and the expected optical depth is finite. By Fubini this equals $\kappa_0\int_0^\infty W(S)\,S^{-1}e^{-S/S_M}\,dS$, where $W(S)$ is the [single-line equivalent width](ladenburg-reiche-single-line-curve-of-growth.md) for strength $S$, an alternative representation. To evaluate it, integrate in $S$ first: Frullani's integral gives $\int_0^\infty (1 - e^{-Sa})S^{-1}e^{-S/S_M}\,dS = \ln(1 + a S_M)$ with $a = m f_L(x)$, and $\int_{\mathbb{R}}\ln\bigl((x^2 + \alpha_L^2 + c)/(x^2 + \alpha_L^2)\bigr)\,dx = 2\pi(\sqrt{\alpha_L^2 + c} - \alpha_L)$ with $c = S_M m\alpha_L/\pi$ and the explicit Lorentz formula with its normalization give the result.

## Depends on

- [Optical depth of an absorbing layer](../../optical-depth-and-transmission/optical-depth.md)
- [Lorentz pressure-broadened and Voigt molecular absorption line profiles](lorentz-pressure-broadening-and-voigt-line-profile.md)
- [Ladenburg–Reiche curve of growth for an isolated Lorentz absorption line](ladenburg-reiche-single-line-curve-of-growth.md)

## Proof depends on

- [Ladenburg–Reiche curve of growth for an isolated Lorentz absorption line](ladenburg-reiche-single-line-curve-of-growth.md)
- [Lorentz pressure-broadened and Voigt molecular absorption line profiles](lorentz-pressure-broadening-and-voigt-line-profile.md)

## Sources

- W. Malkmus, Random Lorentz band model with exponential-tailed S^-1 line-intensity distribution function, J. Opt. Soc. Amer. 57 (1967), 323–329, [DOI:10.1364/JOSA.57.000323](https://doi.org/10.1364/JOSA.57.000323)
- R. M. Goody and Y. L. Yung, Atmospheric Radiation: Theoretical Basis, 2nd ed., Oxford University Press (1989), Section 4.6.3, [DOI:10.1093/oso/9780195051346.001.0001](https://doi.org/10.1093/oso/9780195051346.001.0001)
