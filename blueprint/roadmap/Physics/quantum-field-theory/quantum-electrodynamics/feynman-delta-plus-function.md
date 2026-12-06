# Feynman's positive-frequency delta function

Feynman's $\delta_{+}$ keeps only the positive frequencies of the Dirac delta. As a tempered distribution on $\mathbb{R}$ it is the boundary value $(\pi i)^{-1}(x - i\varepsilon)^{-1}$ as $\varepsilon \to 0^+$, and equals $\delta + (\pi i)^{-1}\,\mathrm{p.v.}\,x^{-1}$.

**Definition.** For a complex-valued Schwartz function $\phi$ on $\mathbb{R}$ put

$$
\delta_{+}(\phi) = \lim_{\varepsilon \to 0^{+}} \frac{1}{\pi i} \int_{\mathbb{R}} \frac{\phi(x)}{x - i\varepsilon}\, dx .
$$

The limit exists for every $\phi$ and defines a tempered distribution, by the convergence of the Plemelj pairings $u_{-,\varepsilon}$.

**Identities to be proved.** For every Schwartz function $\phi$:

1. Principal-value form:

    $$
    \delta_{+}(\phi) = \phi(0) + \frac{1}{\pi i}\, \lim_{\varepsilon \to 0^{+}} \int_{|x| \ge \varepsilon} \frac{\phi(x)}{x}\, dx .
    $$

2. Positive-frequency form: with $\hat\phi(\omega) = \int_{\mathbb{R}} e^{-i\omega x} \phi(x)\, dx$,

    $$
    \delta_{+}(\phi) = \frac{1}{\pi} \int_{0}^{\infty} \hat\phi(\omega)\, d\omega .
    $$

This is the distributional meaning of Feynman's formula $\delta_{+}(x) = \int_0^\infty e^{-i\omega x}\, d\omega/\pi$; the frequency integral of the function $e^{-i\omega x}$ alone does not converge.

Conventions: $\delta_{+}$ is complex-linear in $\phi$. The sign in $x - i\varepsilon$ is the one that selects $\omega > 0$ for the kernel $e^{-i\omega x}$. The negative-frequency function $\delta_{-}(\phi) = \lim_{\varepsilon \to 0^+} (-\pi i)^{-1} \int \phi(x)\,(x + i\varepsilon)^{-1}\, dx$ is $(1/\pi)\int_{-\infty}^{0} \hat\phi$, and $\delta_{+} + \delta_{-} = 2\delta$.

The linked principal-value page states existence for real-valued test functions; identity 1 uses it for the real and imaginary parts of $\phi$ separately and extends by complex linearity.

Scope: the page is the one-variable distribution. Feynman applies it to $x = s^2 = t^2 - r^2$, the squared interval between two space-time points; making $\delta_{+}(s^2)$ a distribution on Minkowski space (a pullback of a distribution by the non-submersive map $s^2$ at the origin) is a separate task.

## Expansion

Identity 1 is the Sokhotski–Plemelj formula $(x - i\varepsilon)^{-1} \to \mathrm{p.v.}\,x^{-1} + i\pi\delta$: split $(x - i\varepsilon)^{-1} = x/(x^2+\varepsilon^2) + i\varepsilon/(x^2+\varepsilon^2)$; the second term is $\pi$ times a Poisson kernel, which tends to $\pi\delta$, and the first tends to the principal value. Identity 2 follows from $\int_0^\infty e^{-i\omega x - \varepsilon\omega}\, d\omega = (i(x - i\varepsilon))^{-1}$ and Fubini, then $\varepsilon \to 0^+$ by dominated convergence. In Feynman's paper the function appears as the photon propagator, the amplitude for exchanging a quantum of positive energy.

Statement prerequisites:

- [The tempered distributions $(x \pm i\varepsilon)^{-1}$ converge as $\varepsilon \to 0^+$](../../../Analysis/distributions/sokhotski-plemelj-formula/exists-tempered-distribution-tendsto-inv.md)
- [Existence of the Cauchy principal value of $\varphi(x)/x$](../../../Analysis/distributions/cauchy-principal-value-exists.md)

Proof prerequisites:

- [The tempered distributions $(x \pm i\varepsilon)^{-1}$ converge as $\varepsilon \to 0^+$](../../../Analysis/distributions/sokhotski-plemelj-formula/exists-tempered-distribution-tendsto-inv.md)
- [Existence of the Cauchy principal value of $\varphi(x)/x$](../../../Analysis/distributions/cauchy-principal-value-exists.md)

## Sources

- R. P. Feynman, "Space-Time Approach to Quantum Electrodynamics", Physical Review 76 (1949), 769–789, Sec. 2, Eq. (3), $\delta_+(x) = \int_0^\infty e^{-i\omega x}\,d\omega/\pi = \lim_{\epsilon \to 0} (\pi i)^{-1}/(x - i\epsilon) = \delta(x) + (\pi i x)^{-1}$, and its use at $s_{56}^2 = t_{56}^2 - r_{56}^2$, p. 772. https://doi.org/10.1103/PhysRev.76.769. Open copy of the published article (a scan of the journal pages) in the author's institutional repository: https://authors.library.caltech.edu/records/ppc9p-p4r89 (p. 772 is page 4 of the file)
