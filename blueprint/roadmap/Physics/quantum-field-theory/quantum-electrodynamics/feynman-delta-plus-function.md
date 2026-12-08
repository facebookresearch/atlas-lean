# Feynman's positive-frequency delta function

Feynman's $\delta_{+}$ keeps only the positive frequencies of the Dirac delta. As a tempered distribution on $\mathbb{R}$ it is the boundary value $(\pi i)^{-1}(x - i\varepsilon)^{-1}$ as $\varepsilon \to 0^+$.

**Definition.** For a complex-valued Schwartz function $\phi$ on $\mathbb{R}$ put

$$
\delta_{+}(\phi) = \lim_{\varepsilon \to 0^{+}} \frac{1}{\pi i} \int_{\mathbb{R}} \frac{\phi(x)}{x - i\varepsilon}\, dx .
$$

The limit exists for every $\phi$ and defines a tempered distribution, by the convergence of the Plemelj pairings $u_{-,\varepsilon}$. The distribution is complex-linear in $\phi$ and is defined on the real line.

## Expansion

Its principal-value form $\delta_{+}(\phi) = \phi(0) + (\pi i)^{-1}\,\mathrm{p.v.}\int \phi(x)/x\, dx$ and positive-frequency form $\delta_{+}(\phi) = \pi^{-1}\int_0^\infty \hat\phi(\omega)\, d\omega$ are stated separately: [Principal-value and positive-frequency forms of Feynman's δ₊](feynman-positive-frequency-delta.md).

Statement prerequisites:

- [The tempered distributions $(x \pm i\varepsilon)^{-1}$ converge as $\varepsilon \to 0^+$](../../../Analysis/distributions/sokhotski-plemelj-formula/exists-tempered-distribution-tendsto-inv.md)

## Sources

- R. P. Feynman, "Space-Time Approach to Quantum Electrodynamics", Physical Review 76 (1949), 769–789, Sec. 2, Eq. (3), $\delta_+(x) = \int_0^\infty e^{-i\omega x}\,d\omega/\pi = \lim_{\epsilon \to 0} (\pi i)^{-1}/(x - i\epsilon) = \delta(x) + (\pi i x)^{-1}$, and its use at $s_{56}^2 = t_{56}^2 - r_{56}^2$, p. 772. https://doi.org/10.1103/PhysRev.76.769. Open copy of the published article (a scan of the journal pages) in the author's institutional repository: https://authors.library.caltech.edu/records/ppc9p-p4r89 (p. 772 is page 4 of the file)
