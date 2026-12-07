# Exponential-sum cancellation over multiplicative subgroups of $\mathbb{F}_p$

Additive characters of $\mathbb{F}_p$ exhibit power-saving cancellation over every multiplicative subgroup $H \le \mathbb{F}_p^\times$ of size $|H| \ge p^\delta$ for any fixed $\delta > 0$.

For every real $\delta > 0$ there exist $\varepsilon = \varepsilon(\delta) > 0$ and a prime threshold $p_0(\delta)$ such that for every prime $p \ge p_0(\delta)$, every multiplicative subgroup $H \le \mathbb{F}_p^\times$ with $|H| \ge p^\delta$, and every nonzero residue $a \in \mathbb{F}_p^\times$,

$$\left| \sum_{x \in H} e^{2\pi i a x / p} \right| \le |H| p^{-\varepsilon}.$$

This improves on the classical Gauss-sum square-root barrier $|H| > p^{1/2}$ all the way down to arbitrary small powers $p^\delta$. Because $H$ is multiplicatively closed ($H \cdot H = H$), the prime-field sum-product theorem forces rapid growth of iterated sumsets $k H$ (and decay of the $\ell^2$ norm of $k$-fold additive convolutions of $\mathbf{1}_H$), which by the finite Fourier Plancherel identity and multiplicative invariance yields uniform cancellation at every nonzero frequency $a \in \mathbb{F}_p^\times$.

## Depends on

None.

## Proof depends on

- [Bourgain–Glibichuk–Konyagin sum-product theorem for small subsets of $\mathbb{F}_p$](bourgain-glibichuk-konyagin-sum-product-small-sets.md)
- [Additive energy to small-doubling bridge in abelian groups](additive-multiplicative-energy-bsg-bridge.md)
- [Plancherel formula on a finite abelian group](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-plancherel.md)

## Sources

- J. Bourgain and S. V. Konyagin, *Estimates for the number of sums and products and for exponential sums over subgroups in fields of prime order*, C. R. Math. Acad. Sci. Paris 337(2) (2003), 75–80, [DOI: 10.1016/s1631-073x(03)00281-4](https://doi.org/10.1016/s1631-073x(03)00281-4).
- J. Bourgain, A. A. Glibichuk, and S. V. Konyagin, *Estimates for the number of sums and products and for exponential sums in fields of prime order*, J. London Math. Soc. 73(2) (2006), 380–398, Theorem 5, [DOI: 10.1112/s0024610706022721](https://doi.org/10.1112/s0024610706022721).
