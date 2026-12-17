# Concentration of the Gaussian spectral initialization matrix

Fix $0<\eta<1$. There exist constants $C_\eta,\gamma_\eta>0$ such that the following holds for integers $n\ge 2$ and $m\ge 1$ with $m\ge C_\eta n\log n$, where $\log$ is the natural logarithm. Let $x\in\mathbb C^n$ be a fixed Euclidean unit vector. For $1\le r\le m$, take $a_r=g_r+ih_r$, where all $g_r,h_r$ are independent centered real Gaussian vectors with covariance $I_n/2$. Let $Y=m^{-1}\sum_{r=1}^m |a_r^*x|^2 a_ra_r^*$ be the spectral initialization matrix. Then

$$
\mathbb P\bigl(\|Y-(I_n+xx^*)\|_{\mathrm{op}}\le\eta\bigr)
\ge 1-5e^{-\gamma_\eta n}-4n^{-2}.
$$

Here $I_n$ is the identity, $^*$ denotes conjugate transpose, and the operator norm is induced by the Euclidean norm.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. J. Candès, X. Li, and M. Soltanolkotabi, “Phase retrieval via Wirtinger flow: Theory and algorithms,” IEEE Trans. Inform. Theory 61 (2015), 1985–2007, doi:10.1109/TIT.2015.2399924, arXiv:1407.1065v3, Appendix A.4.2, equation (A.2) and its probability bound.
