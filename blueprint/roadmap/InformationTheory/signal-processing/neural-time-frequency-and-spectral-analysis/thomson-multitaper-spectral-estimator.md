# Thomson's multitaper spectral estimator

Thomson's multitaper spectral estimator averages direct periodograms computed with the leading $K$ orthogonal Slepian tapers, trading a controlled frequency resolution $2W$ for dramatically lower variance and minimal broadband leakage.

**Definition.** Let $x = (x_0, \dots, x_{N-1})^{\mathsf{T}}$ be a finite sample of length $N \ge 1$ from a zero-mean weakly stationary discrete-time process with spectral density $S(f)$ on $[-1/2, 1/2]$. Fix a half-bandwidth $W \in (0, 1/2)$ and a taper count $K \in \{1, \dots, N\}$ (canonically $K = \lfloor 2 N W \rfloor - 1$ when $2 N W \ge 2$). For each $k \in \{0, \dots, K - 1\}$, the $k$-th **tapered Fourier transform** (eigencoefficient) and $k$-th **direct eigenspectrum** are

$$
J_k(f) = \sum_{n=0}^{N-1} v_n^{(k)}(N, W)\,x_n\,e^{-2\pi i f n}, \qquad \hat{S}_k^{\mathrm{mt}}(f) = |J_k(f)|^2.
$$

Given nonnegative weights $w_0, \dots, w_{K-1} \ge 0$ with $\sum_{k=0}^{K-1} w_k = 1$, the **Thomson multitaper spectral estimator** is

$$
\hat{S}^{\mathrm{mt}}(f) = \sum_{k=0}^{K-1} w_k\,\hat{S}_k^{\mathrm{mt}}(f),
$$

with the **uniform multitaper estimator** taking $w_k = 1 / K$ and the **eigenvalue-weighted estimator** taking $w_k = \lambda_k / \sum_{j=0}^{K-1} \lambda_j$ (each $\lambda_k = \lambda_k(N, W) > 0$).

## Depends on

- [Slepian discrete prolate spheroidal sequences (DPSS)](discrete-prolate-spheroidal-sequences.md)
- [Variational spectral-concentration optimality and tridiagonal commutation of DPSS](slepian-spectral-concentration-optimality.md)

## Proof depends on

- [Slepian discrete prolate spheroidal sequences (DPSS)](discrete-prolate-spheroidal-sequences.md)
- [Variational spectral-concentration optimality and tridiagonal commutation of DPSS](slepian-spectral-concentration-optimality.md)

## Related topics

- [Bochner's theorem](../../../Probability/characteristic-functions/bochner-s-theorem/bochner.md)

## Sources

- D. J. Thomson, "Spectrum estimation and harmonic analysis", *Proceedings of the IEEE* 70(9) (1982), 1055–1096, Sections II–V, [doi:10.1109/PROC.1982.12433](https://doi.org/10.1109/PROC.1982.12433).
- D. B. Percival and A. T. Walden, *Spectral Analysis for Physical Applications*, Cambridge University Press, 1993, Section 7.1, [doi:10.1017/CBO9780511622762](https://doi.org/10.1017/CBO9780511622762).
