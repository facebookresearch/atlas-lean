# Spiked spherical 2-spin landscape and BBP eigenvector alignment

Adding a rank-one quadratic spike $\lambda N (\langle \sigma, v\rangle / N)^2$ to the pure $2$-spin Hamiltonian preserves exact topological triviality ($2N$ critical points, complexity $0$) for all $\lambda \ge 0$ while triggering the BBP alignment transition at $\lambda = 1/\sqrt{2}$.

Let $N \ge 2$, let $v \in S^{N-1}(\sqrt{N})$ be a deterministic spike vector ($\|v\|_2 = \sqrt{N}$), and for $\lambda \ge 0$ consider the rank-one spiked spherical $2$-spin Hamiltonian on $S^{N-1}(\sqrt{N})$:

$$
H_{N, 2, \lambda}(\sigma) := H_{N, 2}(\sigma) + \lambda N \left(\frac{\langle \sigma, v \rangle}{N}\right)^{\!2}
= \left\langle \sigma,\; \bigl(W_N + \lambda\, u u^\top\bigr)\, \sigma \right\rangle,
$$

where $u := v / \sqrt{N} \in S^{N-1}(1)$ and $W_N \sim \mathrm{GOE}^N$ has semicircle support $[-\sqrt{2}, \sqrt{2}]$ (off-diagonal variance $1 / (2N)$, diagonal variance $1 / N$). Equivalently, multiplying by $\sqrt{2}$ gives standard $\mathrm{GOE}$ with support $[-2, 2]$ and spike parameter $\tilde{\lambda} = \sqrt{2}\, \lambda$.

**Theorem (Spiked $p = 2$ triviality and BBP alignment; Féral–Péché, 2007; Benaych-Georges–Nadakuditi, 2011).**

1. (Topological triviality for all $\lambda \ge 0$.) Because $W_N + \lambda u u^\top$ is a real symmetric $N \times N$ matrix whose eigenvalues are almost surely simple for every $\lambda \ge 0$, the stationary points of $H_{N, 2, \lambda}$ on $S^{N-1}(\sqrt{N})$ are almost surely the $2N$ scaled normalized eigenvectors $\pm \sqrt{N} \hat{v}_k$ of $W_N + \lambda u u^\top$. Hence $\operatorname{Crt}_N(\mathbb{R}) = 2N$ a.s. and the exponential complexity vanishes identically: $\lim_{N \to \infty} N^{-1} \log \mathbb{E}[\operatorname{Crt}_N(\mathbb{R})] = 0$.

2. (BBP spectral detachment and spike recovery.) Let $\hat{\sigma}_{\max} \in S^{N-1}(\sqrt{N})$ be a global maximizer of $H_{N, 2, \lambda}$ (corresponding to the top eigenvalue $\lambda_{\max}(W_N + \lambda u u^\top)$). The critical BBP threshold in this normalization is $\lambda_{\mathrm{BBP}} = 1 / \sqrt{2}$ (corresponding to $\tilde{\lambda}_{\mathrm{BBP}} = 1$ for semicircle support $[-2, 2]$):
   - for $0 \le \lambda \le 1 / \sqrt{2}$, $N^{-1} H_{N, 2, \lambda}(\hat{\sigma}_{\max}) \to \sqrt{2}$ and $R(\hat{\sigma}_{\max}, v)^2 \to 0$ almost surely;
   - for $\lambda > 1 / \sqrt{2}$, an outlier eigenvalue detaches strictly above the semicircle edge and the global maximizer achieves positive squared overlap with the spike:

$$
\frac{1}{N} H_{N, 2, \lambda}(\hat{\sigma}_{\max}) \;\xrightarrow{\;\text{a.s.}\;}\; \lambda + \frac{1}{2\lambda} > \sqrt{2},
\qquad
R(\hat{\sigma}_{\max}, v)^2 \;\xrightarrow{\;\text{a.s.}\;}\; 1 - \frac{1}{2\lambda^2} > 0.
$$

## Depends on

- [Eigenvector classification of critical points in the spherical 2-spin model](p2-spherical-model-eigenvector-critical-points.md): exact $2N$ eigenvector classification for symmetric quadratic forms on $S^{N-1}(\sqrt{N})$
- [Zero annealed complexity and topological triviality for p = 2](p2-spherical-model-zero-complexity-triviality.md): zero exponential complexity of quadratic spherical landscapes
- [Wigner's semicircle law](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/wigner-semicircle.md): semicircle bulk spectrum of $W_N \sim \mathrm{GOE}^N$
- [Bai–Yin theorem](../../../Probability/high-dimensional-probability/operator-norm-of-random-matrices/tendsto-wigner-op-norm-div-sqrt.md): top-eigenvalue edge $\sqrt{2}$ of unspiked $W_N$

## Proof depends on

- [Eigenvector classification of critical points in the spherical 2-spin model](p2-spherical-model-eigenvector-critical-points.md): stationarity equivalence with the eigenproblem $(W_N + \lambda u u^\top)\sigma = \mu \sigma$
- [Wigner's semicircle law](../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/wigner-semicircle.md): Stieltjes transform $G_{\mathrm{sc}}(z) = z - \sqrt{z^2 - 2}$ solving $1/\lambda = G_{\mathrm{sc}}(z)$ for the outlier and eigenvector overlap

## Sources

- D. Féral and S. Péché, "The Largest Eigenvalue of Rank One Deformation of Large Wigner Matrices", *Communications in Mathematical Physics* 272 (2007), 185–228, Theorem 1.1, [doi:10.1007/s00220-007-0209-3](https://doi.org/10.1007/s00220-007-0209-3).
- F. Benaych-Georges and R. R. Nadakuditi, "The eigenvalues and eigenvectors of finite, low rank perturbations of large random matrices", *Advances in Mathematics* 227 (2011), 494–521, Theorems 2.1 and 2.3, [doi:10.1016/j.aim.2011.02.007](https://doi.org/10.1016/j.aim.2011.02.007).
