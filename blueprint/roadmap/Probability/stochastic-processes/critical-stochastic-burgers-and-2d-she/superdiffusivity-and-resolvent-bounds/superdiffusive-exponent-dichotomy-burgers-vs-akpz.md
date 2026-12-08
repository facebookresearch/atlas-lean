# Rigorous logarithmic-exponent dichotomy between critical 2D AKPZ and 2D stochastic Burgers

Although both 2D AKPZ and 2D conservative stochastic Burgers are scaling-critical at $d = 2$ with Gaussian invariant laws, they belong to strictly distinct logarithmic universality classes: exponent $1/2$ for 2D AKPZ versus exponent $2/3$ for 2D stochastic Burgers, in both weak and strong coupling.

Combine the weak-coupling and strong-coupling theorems for the stationary regularized 2D AKPZ equation ($\lambda \neq 0$, $Q = \operatorname{diag}(1, -1)$) and the stationary regularized 2D conservative stochastic Burgers equation ($\lambda \neq 0$, $\mathfrak{w} \in \mathbb{R}^2 \setminus \{0\}$) on $\mathbb{T}^2_N$.

**Theorem (Distinct critical 2D logarithmic universality classes).**

1. *(Strong-coupling Laplace-transform separation.)* Comparing the identically normalized Laplace transforms $\widetilde{\mathcal{D}}_N^{\mathrm{AKPZ}}(\mu) := \mu^2 \int_0^\infty e^{-\mu t}\, t\, D_N^{\mathrm{AKPZ}}(t)\,dt = \mu \mathcal{D}_N^{\mathrm{AKPZ}}(\mu)$ and $\widetilde{\mathcal{D}}_N^{\mathrm{SBE}}(\mu) := \mu^2 \int_0^\infty e^{-\mu t}\, t\, D_N^{\mathrm{SBE}}(t)\,dt = \mu^2 \widehat{D}_N^{\mathrm{SBE}}(\mu)$ as $N \to \infty$ followed by $\mu \downarrow 0$,

$$
\lim_{\mu \downarrow 0} \frac{\log\bigl(\limsup_{N\to\infty} \widetilde{\mathcal{D}}_N^{\mathrm{AKPZ}}(\mu)\bigr)}{\log\log \mu^{-1}} = \lim_{\mu \downarrow 0} \frac{\log\bigl(\liminf_{N\to\infty} \widetilde{\mathcal{D}}_N^{\mathrm{AKPZ}}(\mu)\bigr)}{\log\log \mu^{-1}} = \frac{1}{2},
$$

whereas

$$
\lim_{\mu \downarrow 0} \frac{\log\bigl(\limsup_{N\to\infty} \widetilde{\mathcal{D}}_N^{\mathrm{SBE}}(\mu)\bigr)}{\log\log \mu^{-1}} = \lim_{\mu \downarrow 0} \frac{\log\bigl(\liminf_{N\to\infty} \widetilde{\mathcal{D}}_N^{\mathrm{SBE}}(\mu)\bigr)}{\log\log \mu^{-1}} = \frac{2}{3}.
$$

In particular, the ratio of the 2D SBE bulk diffusivity transform to the 2D AKPZ bulk diffusivity transform diverges like $(\log \mu^{-1})^{1/6}$ (up to iterated logarithms) as $\mu \downarrow 0$.
2. *(Weak-coupling large-$\hat{\lambda}$ separation.)* The exact weak-coupling effective diffusivities likewise separate cleanly at large coupling: $\nu_{\mathrm{eff}}^{\mathrm{AKPZ}}(\hat{\lambda}) = \sqrt{1 + 2\hat{\lambda}^2/\pi} \sim (2/\pi)^{1/2} \hat{\lambda}$ versus the longitudinal SBE diffusivity $1 + |\mathfrak{w}|^2 D_{\mathrm{SHE}}(\mathfrak{w}) = \bigl(1 + \frac{3|\mathfrak{w}|^2}{2\pi}\bigr)^{2/3} \sim \bigl(\frac{3}{2\pi}\bigr)^{2/3} |\mathfrak{w}|^{4/3}$.

## Depends on

- [Strong-coupling $(\log t)^{1/2}$ superdiffusivity of the stationary 2D AKPZ equation](sqrt-log-t-superdiffusivity-of-stationary-2d-akpz.md)
- [Strong-coupling $(\log t)^{2/3}$ superdiffusivity of the 2D stochastic Burgers equation](log-t-two-thirds-superdiffusivity-of-2d-stochastic-burgers.md)
- [Weak-coupling Gaussian scaling limits for 2D AKPZ and 2D stochastic Burgers](weak-coupling-gaussian-scaling-limit-of-2d-burgers-and-akpz.md)

## Proof depends on

- [Strong-coupling $(\log t)^{1/2}$ superdiffusivity of the stationary 2D AKPZ equation](sqrt-log-t-superdiffusivity-of-stationary-2d-akpz.md)
- [Strong-coupling $(\log t)^{2/3}$ superdiffusivity of the 2D stochastic Burgers equation](log-t-two-thirds-superdiffusivity-of-2d-stochastic-burgers.md)
- [Weak-coupling Gaussian scaling limits for 2D AKPZ and 2D stochastic Burgers](weak-coupling-gaussian-scaling-limit-of-2d-burgers-and-akpz.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Theorem 1.1, [Wiley](https://doi.org/10.1002/cpa.22108).
- G. Cannizzaro, M. Gubinelli, and F. Toninelli, *Gaussian fluctuations for the stochastic Burgers equation in dimension $d \ge 2$*, Comm. Math. Phys. 405 (2024), article 89, Theorem 1.3, [Springer](https://doi.org/10.1007/s00220-024-04966-z).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), pp. 85–118, Theorem 3.1.1, [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
