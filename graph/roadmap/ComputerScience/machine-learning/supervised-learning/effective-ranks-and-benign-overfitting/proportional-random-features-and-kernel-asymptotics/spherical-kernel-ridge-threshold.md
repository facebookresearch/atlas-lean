# Spectral condition and ridge threshold for spherical kernels

Fix an integer $\ell\ge 0$. Consider a sequence of functions $h_d:\mathbb R\to\mathbb R$ in dimensions $d\ge 2$. The level-$\ell$ condition of Ghorbani, Mei, Misiakiewicz and Montanari requires the following:

- $H_d(x,z)=h_d(\langle x,z\rangle/d)$ is a positive semidefinite kernel on the sphere of radius $\sqrt d$ in $\mathbb R^d$.
- For the law $\nu_d$ of the first coordinate of a uniform point on this sphere, $t\mapsto h_d(t/\sqrt d)$ belongs to $L^2(\nu_d)$.
- With $\xi_{d,k}=\xi_{d,k}(h_d)$ the Gegenbauer coefficient per harmonic and $B(d,k)$ the dimension in degree $k$, there is a constant $c_\ell>0$ independent of $d$ such that

$$
\frac{d^\ell\min_{0\le k\le\ell}\xi_{d,k}}
{\sum_{k=\ell+1}^{\infty} B(d,k)\,\xi_{d,k}}\ge c_\ell.
$$

The ratio is a real quotient and requires a nonzero denominator. The ridge threshold is the numerator

$$
\lambda_*(d,\ell)=d^\ell\min_{0\le k\le\ell}\xi_{d,k}.
$$

## Depends on

- [Degree projections on the data sphere](data-sphere-degree-projections.md)
- [Gegenbauer coefficients of a spherical kernel](spherical-kernel-coefficients.md)
- [Positive-definite kernel](../../../../../Analysis/hilbert-spaces/positive-definite-kernels/is-pos-def-kernel.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

None.

## Sources

- B. Ghorbani, S. Mei, T. Misiakiewicz and A. Montanari, *Linearized two-layers neural networks in high dimension*, [arXiv:1904.12191v3 (2020), §3.2, pp. 15–16, (18), Assumption 3 and (19)](https://arxiv.org/pdf/1904.12191v3#page=15) for the condition; [Theorem 4, (20)](https://arxiv.org/pdf/1904.12191v3#page=16) for the threshold. Journal edition: [The Annals of Statistics 49(2) (2021), 1029–1054](https://doi.org/10.1214/20-AOS1990) (not read; unverified).
