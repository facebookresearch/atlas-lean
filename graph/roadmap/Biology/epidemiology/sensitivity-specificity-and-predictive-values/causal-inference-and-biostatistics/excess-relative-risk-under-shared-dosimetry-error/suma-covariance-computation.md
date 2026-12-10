# Efficient computation of the transformed dose covariance

For $p \ge 1$, a $p \times n$
matrix $A$ and an $n \times k$ matrix $R$ of $k \ge 2$ dose replicates (columns are samples), the
unbiased sample covariance of the transformed replicates $A R$ is
$A \widehat{\operatorname{Cov}}(R) A^{\mathsf T}$.
Counted in unit-cost real operations over dense loops, transforming first and then taking the
covariance takes $\Theta(p n k + p^2 k)$ work, against $\Theta(n^2 k + p^2 n^2)$ for taking the dose
covariance first and contracting it directly, as all three dimensions grow.

## Sources

- Z. Zhang et al., "Correction of confidence intervals in excess relative risk models using Monte Carlo dosimetry systems with shared errors", PLoS ONE 12(4) (2017), e0174641, Data and methods, the efficient calculation of the correction term, https://doi.org/10.1371/journal.pone.0174641.
