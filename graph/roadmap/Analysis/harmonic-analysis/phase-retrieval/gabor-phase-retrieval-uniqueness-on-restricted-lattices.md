# Lattice uniqueness for compactly supported and multi-window Gabor phase retrieval

Although single-window lattice spectrogram sampling fails on all of $L^2(\mathbb{R})$, uniqueness from lattice measurements is restored either by imposing compact-support priors on the signal or by measuring with a suitable finite family of multiple Gabor windows.

Let $\phi(t) = 2^{1/4} e^{-\pi t^2}$ be the Gaussian window.

1. **Compactly supported signals (Grohs–Liehr).** For every $c > 0$ and every $b > 0$, every signal $f \in L^4([-c/2, c/2])$ (viewed as a function on $\mathbb{R}$ vanishing outside $[-c/2, c/2]$) is uniquely determined up to a global unimodular phase factor $e^{i\theta}$ by its Gaussian spectrogram lattice samples

$$
\bigl\{ |V_\phi f(k / b, n / (2c))| : k, n \in \mathbb{Z} \bigr\}
$$

on the lattice $b^{-1} \mathbb{Z} \times (2c)^{-1} \mathbb{Z}$.

2. **Multi-window lattice uniqueness on $L^2(\mathbb{R})$ (Grohs–Liehr–Rathmair).** Let $h_0, h_1$ be the first two Hermite functions and, for $p = (\lambda, \mu) \in \mathbb{C}^2$, let $g_p = \lambda h_0 + \mu h_1$. If $P \subseteq \mathbb{C}^2$ does phase retrieval in $\mathbb{C}^2$ and $A \in \mathrm{GL}_2(\mathbb{R})$ satisfies $|\det A|^{-1} \ge 4$, then every $f \in L^2(\mathbb{R})$ is determined up to a global unimodular phase factor by the samples $\{|V_{g_p} f(z)| : z \in A\mathbb{Z}^2,\ p \in P\}$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Nyquist–Shannon sampling theorem (Whittaker–Shannon interpolation formula)](../fourier-transform/band-limited-functions-and-sampling/nyquist-shannon-sampling-theorem/nyquist-shannon-sampling.md)

## Proof depends on

- [Global uniqueness of continuous Gaussian Gabor phase retrieval](gabor-phase-retrieval-uniqueness-on-phase-space.md)
- [Nyquist–Shannon sampling theorem (Whittaker–Shannon interpolation formula)](../fourier-transform/band-limited-functions-and-sampling/nyquist-shannon-sampling-theorem/nyquist-shannon-sampling.md)
- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)

## Sources

- P. Grohs and L. Liehr, *Injectivity of Gabor phase retrieval from lattice measurements*, Appl. Comput. Harmon. Anal. 62 (2023), 173–193, Theorem 1.4, [doi:10.1016/j.acha.2022.09.001](https://doi.org/10.1016/j.acha.2022.09.001).
- P. Grohs, L. Liehr, and M. Rathmair, *Multi-window STFT phase retrieval: Lattice uniqueness*, J. Funct. Anal. 288 (2025), 110733, Theorem 1.2, [doi:10.1016/j.jfa.2024.110733](https://doi.org/10.1016/j.jfa.2024.110733).
