# MVAR transfer matrix and spectral density factorization

For a stable causal $\mathrm{MVAR}(p)$ process, the frequency-domain transfer matrix $H(\omega) = A(\omega)^{-1}$ is invertible everywhere on $[-\pi, \pi]$ and factors the cross-spectral density matrix as $S(\omega) = H(\omega)\Sigma H(\omega)^H$.

**Theorem.** Let $\{X_t\}_{t \in \mathbb{Z}}$ be the unique weakly stationary causal solution of a stable $\mathrm{MVAR}(p)$ process with innovation covariance $\Sigma \succ 0$. For $\omega \in [-\pi, \pi]$, define the frequency-domain autoregressive matrix and transfer matrix

$$
A(\omega) = I_d - \sum_{k=1}^p A_k e^{-i\omega k}, \qquad H(\omega) = A(\omega)^{-1} = \sum_{j=0}^{\infty} \Phi_j e^{-i\omega j}.
$$

Then:

1. $A(\omega)$ is invertible at every $\omega \in [-\pi, \pi]$, and $H(\omega)$ is smooth and invertible with $H(\omega)^{-1} = A(\omega)$.
2. The cross-spectral density matrix $S(\omega)$ satisfies the exact factorization

$$
S(\omega) = H(\omega)\,\Sigma\,H(\omega)^H \qquad (\omega \in [-\pi, \pi]),
$$

and is strictly Hermitian positive definite ($S(\omega) \succ 0$) at every $\omega \in [-\pi, \pi]$, with inverse spectral matrix $S(\omega)^{-1} = A(\omega)^H \Sigma^{-1} A(\omega)$.

**Proof sketch.** Stability implies $\det A(e^{-i\omega}) \ne 0$ for all $\omega \in [-\pi, \pi]$ and $\sum_{j=0}^\infty \|\Phi_j\| < \infty$. From $X_t = \sum_{j=0}^\infty \Phi_j \varepsilon_{t-j}$, the lag-$h$ autocovariance is $\Gamma(h) = \sum_{j=0}^\infty \Phi_{j+h} \Sigma \Phi_j^{\mathsf{T}}$ (with $\Phi_m = 0$ for $m < 0$). Taking the absolutely convergent Fourier series in $h$ factors as $(\sum_{m=0}^\infty \Phi_m e^{-i\omega m}) \Sigma (\sum_{j=0}^\infty \Phi_j e^{-i\omega j})^H = H(\omega)\Sigma H(\omega)^H$. Since $\Sigma \succ 0$ and $H(\omega)$ is invertible, $S(\omega) \succ 0$ everywhere on $[-\pi, \pi]$.

## Depends on

- [Stability and causal moving-average representation of MVAR(p)](mvar-causality-and-companion-stability.md)
- [Multivariate cross-spectral density matrix and complex coherency](multivariate-cross-spectral-density-matrix.md)

## Proof depends on

- [Stability and causal moving-average representation of MVAR(p)](mvar-causality-and-companion-stability.md)
- [Multivariate cross-spectral density matrix and complex coherency](multivariate-cross-spectral-density-matrix.md)
- [Complex exponentials are eigenfunctions of convolution; the moving-average filter](../filters-and-frequency-response/complex-exponentials-are-eigenfunctions-of-convolution.md)

## Sources

- H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer, 2005, Section 2.1, [doi:10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1).
- L. A. Baccalá and K. Sameshima, "Partial directed coherence: a new concept in neural structure determination", *Biological Cybernetics* 84(6) (2001), 463–474, Section 2, [doi:10.1007/PL00007990](https://doi.org/10.1007/PL00007990).
