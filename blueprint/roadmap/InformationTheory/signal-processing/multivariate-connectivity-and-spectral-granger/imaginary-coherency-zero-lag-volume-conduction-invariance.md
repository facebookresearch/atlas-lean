# Zero-lag volume-conduction rejection by imaginary coherency

Any real instantaneous linear mixture (quasistatic volume conduction) of mutually uncorrelated neural sources yields a purely real cross-spectral matrix with identically zero imaginary coherency across all sensor pairs, even when magnitude coherence equals one.

**Theorem (Nolte et al. 2004).** Let $S_t = (S_{1,t}, \dots, S_{p,t})^{\mathsf{T}}$ be a $p$-channel zero-mean weakly stationary latent source process whose components are mutually uncorrelated at all lags ($\mathbb{E}[S_{k,t} S_{l,t-h}] = 0$ for all $k \ne l$ and $h \in \mathbb{Z}$) with absolutely summable autocovariances, so its cross-spectral matrix is real diagonal: $S_S(\omega) = \operatorname{diag}(s_1(\omega), \dots, s_p(\omega))$ with $s_k(\omega) \ge 0$. Let $L \in \mathbb{R}^{m \times p}$ be any real frequency-independent mixing (lead-field) matrix, and observe $X_t = L S_t$. Then:

1. **Real symmetric sensor cross-spectrum:** For every $\omega \in [-\pi, \pi]$,

$$
S_X(\omega) = L\,S_S(\omega)\,L^{\mathsf{T}} \in \mathbb{R}^{m \times m}
$$

is purely real and symmetric.

2. **Zero-lag artifact rejection:** For every sensor pair $(i, j)$ with $S_{X,ii}(\omega) > 0$ and $S_{X,jj}(\omega) > 0$,

$$
\operatorname{Im} C_{X,ij}(\omega) = 0 \qquad \text{identically for all } \omega \in [-\pi, \pi].
$$

Contrapositively, observing $\operatorname{Im} C_{X,ij}(\omega) \ne 0$ implies that the latent sources cannot be mutually uncorrelated at all lags.

**Synthetic separation example.** With $p = 1$ source $s_1(\omega) > 0$ and two sensors $L = (1, 2)^{\mathsf{T}}$, $S_X(\omega) = s_1(\omega)\begin{pmatrix} 1 & 2 \\ 2 & 4 \end{pmatrix}$ has spurious magnitude coherence $|C_{X,12}(\omega)| = 1$ identically, yet $\operatorname{Im} C_{X,12}(\omega) = 0$ identically.

**Proof sketch.** Since $X_t = L S_t$ with real $L$, $\Gamma_X(h) = L\,\Gamma_S(h)\,L^{\mathsf{T}}$ for every lag $h$, whence $S_X(\omega) = L\,S_S(\omega)\,L^{\mathsf{T}}$. Because $L$ is real and $S_S(\omega)$ is real diagonal, every entry $S_{X,ij}(\omega) = \sum_{k=1}^p L_{ik} L_{jk} s_k(\omega)$ is real, so $\operatorname{Im} S_{X,ij}(\omega) = 0$ and therefore $\operatorname{Im} C_{X,ij}(\omega) = 0$.

## Depends on

- [Imaginary part of coherency](imaginary-part-of-coherency.md)

## Proof depends on

- [Imaginary part of coherency](imaginary-part-of-coherency.md)

## Sources

- G. Nolte, O. Bai, L. Wheaton, Z. Mari, S. Vorbach and M. Hallett, "Identifying true brain interaction from EEG data using the imaginary part of coherency", *Clinical Neurophysiology* 115(10) (2004), 2292–2307, Section 2.1–2.2, Equations (6)–(8), [doi:10.1016/j.clinph.2004.04.029](https://doi.org/10.1016/j.clinph.2004.04.029).
