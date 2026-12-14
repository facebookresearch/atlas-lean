# Area-weighted spherical Empirical Orthogonal Functions (EOFs)

The area-weighted EOFs of a gridded anomaly field are defined from the eigenvectors of $W^{1/2} C W^{1/2}$, where $C$ is the sample covariance and $W$ the diagonal matrix of positive grid weights, so that each pattern captures as much variance in the weighted inner product as possible and the principal components are uncorrelated.

**Data.** A field is sampled at $p \ge 1$ grid points on a sphere of radius $R > 0$ and at $n \ge 2$ times. Grid point $i$ carries a weight $w_i > 0$. Two common choices:

- physical cell areas $A_i$ of a complete partition of the sphere into grid cells, which are positive and sum to $4\pi R^2$ by the [spherical cell-area identity](../../area-weights-of-spherical-grid-cells/spherical-cell-area-sum.md); then weighted sums approximate surface integrals;
- on a regular latitude–longitude grid with spacings $\Delta\varphi$, $\Delta\lambda$ and cell-center latitudes $\varphi_i \in (-\pi/2, \pi/2)$, the dimensionless weights $\cos\varphi_i$, whose sums are not areas; the full cell area is $2R^2 \sin(\Delta\varphi/2)\,\Delta\lambda\,\cos\varphi_i$, a constant multiple $c\cos\varphi_i$ of these weights.

Let $W = \operatorname{diag}(w_1, \dots, w_p)$ and let $X \in \mathbb{R}^{n \times p}$ hold the anomalies, row $t$ being the field at time $t$, with every column mean removed. The sample covariance is $C = X^\top X/(n - 1)$, symmetric positive semidefinite.

**Definition.** Let the weighted covariance $C_w = W^{1/2} C W^{1/2}$ have the eigendecomposition $C_w = U \Lambda U^\top$, with $U = [u_1, \dots, u_p]$ orthogonal and $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_p)$, $\lambda_1 \ge \dots \ge \lambda_p \ge 0$. The $k$-th area-weighted EOF, its principal component and its explained-variance fraction are

$$
e_k = W^{-1/2} u_k, \qquad a_k = X W e_k = X W^{1/2} u_k \in \mathbb{R}^n, \qquad f_k = \frac{\lambda_k}{\sum_{l=1}^{p} \lambda_l} ,
$$

the fraction being defined whenever $\operatorname{tr}(WC) > 0$. Each $e_k$ is fixed only up to sign, and only up to rotation within the eigenspace when $\lambda_k$ is repeated.

**Properties.**

- Orthonormality in the weighted inner product $\langle v, v' \rangle_W = v^\top W v'$: $e_k^\top W e_l = \delta_{kl}$.
- Uncorrelated principal components: $a_k^\top a_l/(n - 1) = \lambda_k\,\delta_{kl}$.
- Variance budget: $\sum_k \lambda_k = \operatorname{tr}(C_w) = \sum_i w_i C_{ii}$, the total variance in the weighted inner product; with cell-area weights it approximates the surface integral of the local variance.
- Reconstruction: $X = \sum_{k=1}^{p} a_k e_k^\top$, because $\sum_k u_k u_k^\top = I_p$.
- Extremal property: among patterns $e$ with $e^\top W e = 1$, the variance $e^\top W C W e$ of the projection $X W e$ is largest, equal to $\lambda_1$, at $e = e_1$. For $p = 1$ the only such patterns are $\pm w_1^{-1/2}$; for $p \ge 2$ the maximizer is determined up to sign exactly when $\lambda_1 > \lambda_2$. Successively, $e_k$ attains the largest such variance, $\lambda_k$, among patterns $W$-orthogonal to $e_1, \dots, e_{k-1}$.

**Rescaling the weights.** Replacing $W$ by $cW$ with a constant $c > 0$ multiplies $C_w$ by $c$. The eigenvectors $u_k$ (for repeated eigenvalues, the eigenspaces), the spatial directions of the EOFs and the explained-variance fractions $f_k$ are unchanged, while the eigenvalues scale as $\lambda_k \mapsto c\,\lambda_k$, the normalized EOFs as $e_k \mapsto c^{-1/2} e_k$ and the principal components as $a_k \mapsto c^{1/2} a_k$. Cell-area and cosine weights on a regular grid therefore give the same patterns up to this normalization, but not identical vectors; for one equatorial cell with $w = 1$ and $w = 4$ the positive normalized patterns are $1$ and $1/2$.

**Why weights.** Without weights, the many grid points crowded near the poles of a latitude–longitude grid would dominate the variance. Weighting the data columns by $\sqrt{w_i}$ before an unweighted analysis gives the same $u_k$, $\lambda_k$ and $a_k$. The extremal property is the Rayleigh-quotient characterization of eigenvalues applied to $v = W^{1/2} e$, which has $v^\top v = e^\top W e$ and $e^\top W C W e = v^\top C_w v$.

## Depends on

- [Cell areas of a latitude partition are nonnegative and sum to 4πR²](../../area-weights-of-spherical-grid-cells/spherical-cell-area-sum.md)

## Proof depends on

- [Cell areas of a latitude partition are nonnegative and sum to 4πR²](../../area-weights-of-spherical-grid-cells/spherical-cell-area-sum.md)

## Sources

- H. von Storch and F. W. Zwiers, Statistical Analysis in Climate Research, Cambridge University Press (1999), Chapter 13, [DOI:10.1017/CBO9780511612336](https://doi.org/10.1017/CBO9780511612336)
- D. S. Wilks, Statistical Methods in the Atmospheric Sciences, 4th ed., Elsevier (2019), Chapter 13, [DOI:10.1016/C2017-0-03921-6](https://doi.org/10.1016/C2017-0-03921-6)
