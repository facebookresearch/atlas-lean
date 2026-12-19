# Coordinate sample variance law in the single-spike model

**Lemma (Johnstone–Lu, §3.2, equation (10)).** Let $x_i=v_i\rho+\sigma z_i$ for $i=1,\ldots,n$, where $\rho\in\mathbb R^p$ is deterministic, $\sigma>0$, and the $v_i\sim N(0,1)$ and $z_i\sim N(0,I_p)$ are all independent. Here $I_p$ is the $p$-dimensional identity matrix. In a fixed orthonormal basis, write $x_{i\nu}$ and $\rho_\nu$ for the coordinates of $x_i$ and $\rho$. For each $\nu\in\{1,\ldots,p\}$, the sample variance computed about the known zero mean satisfies

$$
\frac{1}{n}\sum_{i=1}^n x_{i\nu}^2
\;\overset{d}{=}\; (\sigma^2+\rho_\nu^2)\frac{\chi_n^2}{n},
$$

where $\overset{d}{=}$ denotes equality in distribution and $\chi_n^2$ is a chi-square variable with $n$ degrees of freedom. This is a marginal law for each coordinate.

## Proof depends on

- [Probabilistic PCA covariance](../probabilistic-principal-component-analysis/ppca-cov.md)

## Sources

- I. M. Johnstone and A. Y. Lu, *On consistency and sparsity for principal components analysis in high dimensions*, Journal of the American Statistical Association 104(486) (2009), §3.2, equation (10). <https://doi.org/10.1198/jasa.2009.0121>
