# Bias-leakage optimality and variance reduction of the multitaper estimator

Among all $K$-taper orthonormal spectral estimators of length $N$, Thomson's uniform Slepian estimator uniquely minimizes worst-case broadband leakage outside $[-W, W]$ while reducing white-noise estimator variance by a factor of $K$.

**Theorem (Thomson 1982; Bronez 1992).** Let $\{x_n\}_{n=0}^{N-1}$ be a sample from a zero-mean weakly stationary process with bounded continuous spectral density $0 \le S(f) \le M$ on $[-1/2, 1/2]$, fix $W \in (0, 1/2)$ and $1 \le K \le N$, and let $\hat{S}^{\mathrm{mt}}(f) = \frac{1}{K}\sum_{k=0}^{K-1} |J_k(f)|^2$ be the uniform Thomson multitaper estimator with spectral window $\bar{U}_K(\nu) = \frac{1}{K}\sum_{k=0}^{K-1} |U_k(\nu)|^2$. Then:

1. **Exact expectation and minimal broadband leakage:** For every $f \in [-1/2, 1/2]$,

$$
\mathbb{E}\bigl[\hat{S}^{\mathrm{mt}}(f)\bigr] = \int_{-1/2}^{1/2} \bar{U}_K(f - f')\,S(f')\,df',
$$

where $\int_{-1/2}^{1/2} \bar{U}_K(\nu)\,d\nu = 1$, and writing $d_{\mathbb{T}}(f, f') = \min_{m \in \mathbb{Z}} |f - f' - m|$ for the circular frequency distance modulo $1$, the out-of-band broadband leakage satisfies

$$
\int_{d_{\mathbb{T}}(f, f') > W} \bar{U}_K(f - f')\,S(f')\,df' \le M\!\left(1 - \frac{1}{K}\sum_{k=0}^{K-1} \lambda_k(N, W)\right).
$$

Over all orthonormal $K$-tuples $\{h^{(0)}, \dots, h^{(K-1)}\} \subset \mathbb{R}^N$, the average leakage fraction $1 - \frac{1}{K}\sum_{k=0}^{K-1} \beta^2(h^{(k)}; W)$ is uniquely minimized by the span of the leading $K$ Slepian tapers.

2. **Exact variance reduction on white Gaussian noise:** If $x_0, \dots, x_{N-1} \stackrel{\text{i.i.d.}}{\sim} \mathcal{CN}(0, \sigma^2)$ (circularly symmetric complex Gaussian white noise, $\sigma^2 > 0$), then for every $f \in [-1/2, 1/2]$ and every finite $N$, the eigencoefficients $J_0(f), \dots, J_{K-1}(f)$ are i.i.d. $\mathcal{CN}(0, \sigma^2)$, so

$$
\frac{2 K}{\sigma^2}\,\hat{S}^{\mathrm{mt}}(f) \sim \chi^2_{2K}, \qquad \mathbb{E}\bigl[\hat{S}^{\mathrm{mt}}(f)\bigr] = \sigma^2, \qquad \operatorname{Var}\bigl(\hat{S}^{\mathrm{mt}}(f)\bigr) = \frac{\sigma^4}{K}.
$$

For real white Gaussian noise $x_n \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma^2)$, the same $\chi^2_{2K}$ law holds asymptotically as $N \to \infty$ for every $f \in (0, 1/2)$ (and $\frac{K}{\sigma^2}\hat{S}^{\mathrm{mt}}(f) \sim \chi^2_K$ at $f \in \{0, 1/2\}$).

**Proof sketch.** Substituting $R(m - n) = \int_{-1/2}^{1/2} S(f') e^{2\pi i f'(m-n)}\,df'$ into $\mathbb{E}[|J_k(f)|^2]$ yields the convolution identity; the Ky Fan extremal principle for the trace of $H^{\mathsf{T}} T(N, W) H$ over $H^{\mathsf{T}} H = I_K$ gives the unique minimum broadband leakage. For complex white Gaussian noise, $J_k(f) = \langle \tilde{v}^{(k)}, x \rangle$ with orthonormal columns $\tilde{v}_n^{(k)} = v_n^{(k)} e^{2\pi i f n}$, so unitary invariance of $\mathcal{CN}(0, \sigma^2 I_N)$ implies $J_0(f), \dots, J_{K-1}(f)$ are i.i.d. $\mathcal{CN}(0, \sigma^2)$, making $2|J_k(f)|^2/\sigma^2 \stackrel{\text{i.i.d.}}{\sim} \chi^2_2$.

## Depends on

- [Thomson's multitaper spectral estimator](thomson-multitaper-spectral-estimator.md)
- [Variational spectral-concentration optimality and tridiagonal commutation of DPSS](slepian-spectral-concentration-optimality.md)
- [Chi-square distribution](../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Thomson's multitaper spectral estimator](thomson-multitaper-spectral-estimator.md)
- [Variational spectral-concentration optimality and tridiagonal commutation of DPSS](slepian-spectral-concentration-optimality.md)
- [Chi-square distribution](../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)

## Sources

- D. J. Thomson, "Spectrum estimation and harmonic analysis", *Proceedings of the IEEE* 70(9) (1982), 1055–1096, Sections III–IV, [doi:10.1109/PROC.1982.12433](https://doi.org/10.1109/PROC.1982.12433).
- T. P. Bronez, "On the performance advantage of multitaper spectral analysis", *IEEE Transactions on Signal Processing* 40(12) (1992), 2941–2946, [doi:10.1109/78.175738](https://doi.org/10.1109/78.175738).
- D. B. Percival and A. T. Walden, *Spectral Analysis for Physical Applications*, Cambridge University Press, 1993, Sections 7.1–7.4.
