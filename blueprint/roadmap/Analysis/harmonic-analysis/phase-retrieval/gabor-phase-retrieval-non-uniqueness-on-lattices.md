# Non-uniqueness of single-window STFT phase retrieval on all lattices

In sharp contrast to continuous phase-space measurements, no window $g \in L^2(\mathbb{R})$ and no full-rank lattice $\Lambda \subset \mathbb{R}^2$ (regardless of how small its covolume is) can determine every $f \in L^2(\mathbb{R})$ up to a global phase from the lattice spectrogram samples $|V_g f(\Lambda)|$.

Let $g \in L^2(\mathbb{R})$ be an arbitrary window function and let $\Lambda = A \mathbb{Z}^2 \subset \mathbb{R}^2$ ($A \in \mathrm{GL}_2(\mathbb{R})$) be any full-rank lattice, of arbitrarily high density $|\Lambda|^{-1}$. Then there exist functions $f_+, f_- \in L^2(\mathbb{R})$ with $f_+ \not\sim f_-$ (no constant $\alpha \in \mathbb{T}$ satisfies $f_+ = \alpha f_-$) such that

$$
|V_g f_+(\lambda)| = |V_g f_-(\lambda)| \qquad \text{for all } \lambda \in \Lambda.
$$

In fact, for the Gaussian window $\phi(t) = 2^{1/4} e^{-\pi t^2}$ and a rectangular lattice $a \mathbb{Z} \times b \mathbb{Z}$ ($a, b > 0$), explicit non-equivalent counterexamples exist in $L^2(\mathbb{R})$ (Alaifari–Wellershoff, constructed by combining shifted Gaussians with phases matched at the lattice spacing so that $|\cosh|$ and $|\sinh|$ moduli coincide on $\Lambda$), and Grohs–Liehr extend this discretization barrier to every window $g \in L^2(\mathbb{R})$ and every lattice $\Lambda \subset \mathbb{R}^2$, including real-valued counterexample pairs under mild lattice symmetry conditions.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Gabor system and Gabor frame operator](../gabor-frames/gabor-system-and-frame-operator.md)

## Proof depends on

- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Time-frequency covariance of the Short-Time Fourier Transform](../time-frequency-representations/stft-covariance-property.md)
- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)

## Sources

- R. Alaifari and M. Wellershoff, *Phase retrieval from sampled Gabor transform magnitudes: Counterexamples*, J. Fourier Anal. Appl. 28 (2022), Article 9, [doi:10.1007/s00041-021-09901-7](https://doi.org/10.1007/s00041-021-09901-7).
- P. Grohs and L. Liehr, *On foundational discretization barriers in STFT phase retrieval*, J. Fourier Anal. Appl. 28 (2022), Article 39, Theorem 1.1, [doi:10.1007/s00041-022-09935-5](https://doi.org/10.1007/s00041-022-09935-5).
- P. Grohs and L. Liehr, *Non-uniqueness theory in sampled STFT phase retrieval*, SIAM J. Math. Anal. 55 (2023), 4695–4726, [doi:10.1137/22M1510224](https://doi.org/10.1137/22M1510224).
