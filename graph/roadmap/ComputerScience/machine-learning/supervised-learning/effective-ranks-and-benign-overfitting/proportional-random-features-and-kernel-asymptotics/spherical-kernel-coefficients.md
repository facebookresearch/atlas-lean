# Gegenbauer coefficients of a spherical kernel

Let $d\ge 2$ be an integer. For $X$ uniform on the sphere $S_d$ of radius $\sqrt d$ in $\mathbb R^d$, write $T=X_1$ for its first coordinate and $\nu_d$ for the law of $T$. For each integer $k\ge 0$, let $Q_k^{(d)}$ be the degree-$k$ polynomial on $[-d,d]$ orthogonal to all lower degrees for the law of $\sqrt d\,T$, normalized by $Q_k^{(d)}(d)=1$.

For $h_d:\mathbb R\to\mathbb R$ with $t\mapsto h_d(t/\sqrt d)$ in $L^2(\nu_d)$, set $H_d(x,z)=h_d(\langle x,z\rangle/d)$ for $x,z\in S_d$. Its coefficient per spherical harmonic of degree $k$ is

$$
\xi_{d,k}(h_d)=\int_{-\sqrt d}^{\sqrt d} h_d(t/\sqrt d)\, Q_k^{(d)}(\sqrt d\,t)\,d\nu_d(t).
$$

## Depends on

- [Degree projections on the data sphere](data-sphere-degree-projections.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

None.

## Sources

- B. Ghorbani, S. Mei, T. Misiakiewicz and A. Montanari, *Linearized two-layers neural networks in high dimension*, arXiv:1904.12191v3 (2020), [§3, (13), (18) and Assumption 3(a)](https://arxiv.org/pdf/1904.12191v3#page=14) for the kernel, marginal law and coefficient; [§5.2, pp. 20–21, (32) and (40)](https://arxiv.org/pdf/1904.12191v3#page=20) for the polynomial normalization and coefficient convention. Journal edition: [The Annals of Statistics 49(2) (2021), 1029–1054](https://doi.org/10.1214/20-AOS1990) (not read; unverified).
