# Liouville quantum gravity boundary length measure

For a normalized free-boundary (Neumann) planar Gaussian free field $h$ on $\mathbb{H}$ and $\gamma \in (0, 2)$, the $\gamma$-LQG boundary length measure on $\mathbb{R} = \partial\mathbb{H}$ is the semicircle-average multiplicative chaos limit $\nu_h^\gamma(dx) = \lim_{\varepsilon \downarrow 0} \varepsilon^{\gamma^2/4} e^{\frac{\gamma}{2} h_\varepsilon(x)}\,dx$.

1. **Normalized free-boundary (Neumann) GFF on $\mathbb{H}$:** Let $h_{\mathrm{Neu}}$ be the centered Gaussian random distribution on $\mathbb{H}$ obtained as the orthogonal sum of a zero-boundary continuum GFF on $\mathbb{H}$ and an independent harmonic Gaussian field on $\mathbb{H}$, uniquely normalized by fixing its additive constant so that its average on the upper unit semicircle $\partial\mathbb{D} \cap \mathbb{H}$ is zero; its covariance kernel is

$$
G_{\mathbb{H}}^{\mathrm{Neu}}(z, w) = \log\frac{1}{|z - w|} + \log\frac{1}{|z - \bar{w}|} + 2\log\max(|z|, 1) + 2\log\max(|w|, 1),
$$

so that on the real boundary $x, y \in \mathbb{R}$, $G_{\mathbb{H}}^{\mathrm{Neu}}(x, y) = 2\log\frac{1}{|x - y|} + 2\log\max(|x|, 1) + 2\log\max(|y|, 1)$ (giving semicircle-average variance $2\log r$ at radius $r > 1$ around $0$ and $2\log(1/r)$ at radius $r \in (0, 1)$). Let $h = h_{\mathrm{Neu}} + \mathfrak{h}$ where $\mathfrak{h}$ is a continuous function on $\overline{\mathbb{H}}$ that is harmonic on $\mathbb{H}$ (this fixes the additive constant of $h$, and hence the overall multiplicative scale of $\nu_h^\gamma$).

2. **Semicircle-average boundary length measure:** For $x \in \mathbb{R}$ and $\varepsilon > 0$, let $h_\varepsilon(x)$ denote the average of $h$ over the upper semicircle $\partial B(x, \varepsilon) \cap \mathbb{H}$, which has variance $2\log(1/\varepsilon) + O(1)$ on compact subsets of $\mathbb{R}$. Fix $\gamma \in (0, 2)$ and background charge $Q := \frac{2}{\gamma} + \frac{\gamma}{2}$. Since $h|_{\mathbb{R}}$ is a one-dimensional log-correlated Gaussian field with doubled logarithmic covariance ($d = 1$, effective coupling $\frac{\gamma}{2}\sqrt{2} < \sqrt{2} = \sqrt{2d}$), the **$\gamma$-Liouville quantum gravity boundary length measure** $\nu_h^\gamma$ on $\mathbb{R}$ is defined as the weak-in-probability limit

$$
\nu_h^\gamma(dx) := \lim_{\varepsilon \downarrow 0} \varepsilon^{\gamma^2/4} e^{\frac{\gamma}{2} h_\varepsilon(x)}\, dx.
$$

Under a conformal bijection $\psi : \tilde{D} \to \mathbb{H}$ extending smoothly to a boundary arc $I \subset \partial\tilde{D}$, the boundary length measure on $I$ is defined covariantly via $\tilde{h} = h \circ \psi + Q\log|\psi'|$ by $\nu_{\tilde{h}}^\gamma(A) := \nu_h^\gamma(\psi(A))$ for Borel $A \subseteq I$.

## Depends on

- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](liouville-quantum-gravity-coordinate-change.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)

## Proof depends on

- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](liouville-quantum-gravity-coordinate-change.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)

## Sources

- B. Duplantier and S. Sheffield, *Liouville quantum gravity and KPZ*, Invent. Math. 185 (2011), 333–393, [Springer](https://doi.org/10.1007/s00222-010-0308-1), Section 6.1.
- S. Sheffield, *Conformal weldings of random surfaces: SLE and the quantum gravity zipper*, Ann. Probab. 44 (2016), 3474–3545, [Project Euclid](https://doi.org/10.1214/15-AOP1055), Sections 1.2 and 4.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge Univ. Press (2025), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 3.
