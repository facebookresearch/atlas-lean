# Almost-sure replacement by log-determinant comparison

For each integer $n\ge 1$, let $A_n$ and $B_n$ be random $n\times n$ complex matrices on a common probability space. Write $\|D\|_{\mathrm{HS}}^2=\sum_{i,j=1}^n |D_{ij}|^2$ for any such matrix $D$, and let $I_n$ be the identity. Assume that $\sup_{n\ge 1}n^{-2}(\|A_n\|_{\mathrm{HS}}^2+\|B_n\|_{\mathrm{HS}}^2)$ is finite almost surely. For planar Lebesgue-almost every $z\in\mathbb C$, assume that almost surely both determinants below are nonzero for all sufficiently large $n$ and that

$$\frac{1}{n}\log\left|\det(n^{-1/2}A_n-zI_n)\right|-\frac{1}{n}\log\left|\det(n^{-1/2}B_n-zI_n)\right|\longrightarrow 0.$$

Then on an event of probability one, for every continuous compactly supported $f:\mathbb C\to\mathbb R$, the difference between the integrals of $f$ against the empirical spectral distributions of $n^{-1/2}A_n$ and $n^{-1/2}B_n$ tends to zero.

## Depends on

- [Empirical spectral distribution of a complex matrix](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/complex-matrix-empirical-spectral-distribution.md)

## Proof depends on

None.

## Sources

- T. Tao and V. Vu, with an appendix by M. Krishnapur, "Random matrices: Universality of ESDs and the circular law", The Annals of Probability 38(5) (2010), 2023–2065, doi:10.1214/10-AOP534; arXiv:0807.4898v5, Theorem 2.1, p. 13 (almost-sure case), and Section 3.
