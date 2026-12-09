# Holomorphic phase retrieval in Bargmann–Fock space

Holomorphic phase retrieval asks which subsets $\Gamma \subseteq \mathbb{C}$ are phase-retrieval uniqueness sets for a vector space $\mathcal{F}$ of entire functions—most notably the Segal–Bargmann–Fock space $\mathcal{F}^2(\mathbb{C})$—translating sampled Gaussian Gabor phase retrieval directly into complex-analytic rigidity.

Let $\mathcal{F}$ be a complex vector space of entire functions on $\mathbb{C}$ (in particular $\mathcal{F} = \mathcal{F}^2(\mathbb{C})$ or a space of entire functions of finite order). A subset $\Gamma \subseteq \mathbb{C}$ is a **phase-retrieval uniqueness set** for $\mathcal{F}$ if whenever $F, G \in \mathcal{F}$ satisfy

$$
|F(z)| = |G(z)| \qquad \text{for all } z \in \Gamma,
$$

there exists a unimodular constant $\alpha \in \mathbb{T}$ ($|\alpha| = 1$) such that $F(z) = \alpha G(z)$ for all $z \in \mathbb{C}$.

By the Bargmann–STFT identity $|V_\phi f(x, -\omega)| = e^{-\frac{\pi}{2}|x + i\omega|^2} |(\mathcal{B} f)(x + i\omega)|$ and the unitarity of $\mathcal{B} \colon L^2(\mathbb{R}) \to \mathcal{F}^2(\mathbb{C})$, a subset $\Omega \subseteq \mathbb{R}^2$ is a uniqueness set for Gaussian Gabor phase retrieval on $L^2(\mathbb{R})$ if and only if its complex conjugate image $\tilde{\Omega} = \{x - i\omega : (x, \omega) \in \Omega\} \subseteq \mathbb{C}$ is a phase-retrieval uniqueness set for $\mathcal{F}^2(\mathbb{C})$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)
- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)

## Proof depends on

- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)
- [Unitarity of the Bargmann transform](../time-frequency-representations/bargmann-transform-unitarity.md)

## Sources

- P. Grohs and L. Liehr, *Injectivity of Gabor phase retrieval from lattice measurements*, Appl. Comput. Harmon. Anal. 62 (2023), 173–193, §2, [doi:10.1016/j.acha.2022.09.001](https://doi.org/10.1016/j.acha.2022.09.001).
- L. Liehr, *Arithmetic progressions and holomorphic phase retrieval*, Bull. London Math. Soc. 56 (2024), 3316–3330, §1–§2, [doi:10.1112/blms.13134](https://doi.org/10.1112/blms.13134).
