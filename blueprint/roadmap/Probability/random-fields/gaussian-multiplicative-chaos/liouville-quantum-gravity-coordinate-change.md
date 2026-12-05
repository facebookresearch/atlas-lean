# Conformal coordinate change for $\gamma$-Liouville quantum gravity measures

Under a conformal bijection $\psi : \tilde{D} \to D$, the $\gamma$-Liouville quantum gravity area measure $\mu_h^\gamma$ ($0 < \gamma < 2$) transforms covariantly via $\tilde{h} = h \circ \psi + Q \log |\psi'|$ with background charge $Q = \frac{2}{\gamma} + \frac{\gamma}{2}$.

Fix $\gamma \in (0, 2)$ and set the **Liouville background charge** $Q := \frac{2}{\gamma} + \frac{\gamma}{2}$. Let $h = h_0 + \mathfrak{h}$ where $h_0$ is a continuum zero-boundary GFF on a proper simply connected planar domain $D \subsetneq \mathbb{C}$ and $\mathfrak{h}$ is harmonic on $D$. Define the **$\gamma$-Liouville quantum gravity ($\gamma$-LQG) area measure** via the circle-average limit

$$
\mu_h^\gamma(dz) := \lim_{\varepsilon \downarrow 0} \varepsilon^{\gamma^2/2} e^{\gamma h_\varepsilon(z)}\, dz = \operatorname{CR}(z; D)^{\gamma^2/2} e^{\gamma \mathfrak{h}(z)}\, M_\gamma(dz).
$$

Let $\psi : \tilde{D} \to D$ be a conformal bijection, and define the transformed field $\tilde{h} := h \circ \psi + Q \log |\psi'|$ on $\tilde{D}$. Then almost surely, for every Borel set $A \subset \tilde{D}$,

$$
\mu_h^\gamma\bigl(\psi(A)\bigr) = \mu_{\tilde{h}}^\gamma(A),
$$

reflecting the Euclidean Jacobian $|\psi'|^2$ together with the $\varepsilon$-rescaling factor $|\psi'|^{\gamma^2/2}$ from the circle-average radius.

## Depends on

- [Conformal invariance and domain Markov property of the continuum GFF](../gaussian-free-field/continuum-gff-conformal-invariance-and-domain-markov.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)

## Proof depends on

- [Conformal invariance and domain Markov property of the continuum GFF](../gaussian-free-field/continuum-gff-conformal-invariance-and-domain-markov.md)
- [Log-correlated Gaussian field and circle-average regularization](log-correlated-gaussian-field-and-circle-average.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)

## Sources

- B. Duplantier and S. Sheffield, *Liouville quantum gravity and KPZ*, Invent. Math. 185 (2011), 333–393, Proposition 2.1, [Springer](https://doi.org/10.1007/s00222-010-0308-1).
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 3 (Liouville quantum gravity coordinate change).
