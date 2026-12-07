# Lattice uniqueness for compactly supported and multi-window Gabor phase retrieval

Although single-window lattice spectrogram sampling fails on all of $L^2(\mathbb{R})$, uniqueness from lattice measurements is restored either by imposing compact-support priors on the signal or by measuring with a suitable finite family of multiple Gabor windows.

Let $\phi(t) = 2^{1/4} e^{-\pi t^2}$ be the Gaussian window.

1. **Compactly supported signals (Grohs–Liehr).** For every $c > 0$ and every $b > 0$, every signal $f \in L^2([-c/2, c/2])$ (viewed as a subspace of $L^2(\mathbb{R})$ vanishing outside $[-c/2, c/2]$) is uniquely determined up to a global unimodular phase factor $e^{i\theta}$ by its Gaussian spectrogram lattice samples

$$
\bigl\{ |V_\phi f(k / b, n / (2c))| : k, n \in \mathbb{Z} \bigr\}
$$

on the lattice $b^{-1} \mathbb{Z} \times (2c)^{-1} \mathbb{Z}$.

2. **Multi-window lattice uniqueness on $L^2(\mathbb{R})$ (Grohs–Liehr–Rathmair).** There exist finite window families $\{g_1, \dots, g_K\} \subset L^2(\mathbb{R})$ (for instance built from Gaussians and Hermite windows) and full-rank lattices $\Lambda \subset \mathbb{R}^2$ such that every $f \in L^2(\mathbb{R})$ is uniquely determined up to a global unimodular phase factor by the multi-window lattice spectrogram samples $\{|V_{g_j} f(\lambda)| : \lambda \in \Lambda,\ j = 1, \dots, K\}$.

## Expansion

Decomposing these positive lattice uniqueness theorems into elementary steps requires: (i) for compactly supported $f \in L^2([-c/2, c/2])$, Paley–Wiener bandlimitedness of the frequency slice $\omega \mapsto |V_\phi f(x, \omega)|^2$ (allowing exact recovery of $|V_\phi f(x, \omega)|^2$ for all $\omega \in \mathbb{R}$ from samples at spacing $(2c)^{-1}$ by Shannon sampling) followed by completeness of Gaussian translates $x \in b^{-1} \mathbb{Z}$ (Zalik's theorem); and (ii) for multi-window uniqueness on $L^2(\mathbb{R})$, expressing $|V_{h_j} f|^2$ for Hermite windows in terms of Wirtinger derivatives of $|\mathcal{B} f|^2$ on $\Lambda$ and proving uniqueness for Hermitian-jet sampling in $\mathcal{F}^2(\mathbb{C})$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Nyquist–Shannon sampling theorem (Whittaker–Shannon interpolation formula)](../fourier-transform/nyquist-shannon-sampling-theorem/nyquist-shannon-sampling.md)

## Proof depends on

- [Global uniqueness of continuous Gaussian Gabor phase retrieval](gabor-phase-retrieval-uniqueness-on-phase-space.md)
- [Nyquist–Shannon sampling theorem (Whittaker–Shannon interpolation formula)](../fourier-transform/nyquist-shannon-sampling-theorem/nyquist-shannon-sampling.md)
- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)

## Sources

- P. Grohs and L. Liehr, *Injectivity of Gabor phase retrieval from lattice measurements*, Appl. Comput. Harmon. Anal. 62 (2023), 173–193, Theorem 1.1, [doi:10.1016/j.acha.2022.09.001](https://doi.org/10.1016/j.acha.2022.09.001).
- P. Grohs, L. Liehr, and M. Rathmair, *Multi-window STFT phase retrieval: Lattice uniqueness*, J. Funct. Anal. 288 (2025), 110733, [doi:10.1016/j.jfa.2024.110733](https://doi.org/10.1016/j.jfa.2024.110733).
