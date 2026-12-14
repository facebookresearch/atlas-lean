# LD-residual genetic relationship matrix

Let $N,M$ be nonnegative integers, $X$ any real $N\times M$ matrix and $P(j)$ any subset of the column indices for each column $j$. Let $B_j$ be the [submatrix of selected columns](predecessor-matrix.md), keeping all rows, and $x_j$ the $j$-th column of $X$. Its [LD residual](ld-residual.md) is

$$r_j=x_j-B_j(B_j^\top B_j)^{-1}B_j^\top x_j.$$

The inverse is set to the zero matrix when the Gram matrix is singular, in which case $r_j=x_j$. Let $R$ be the [matrix of residual columns](ld-residual-matrix.md), and let $s$ be the [sum of their empirical variances](total-residual-variance.md), each computed by averaging squared deviations from its sample mean with divisor $N$ for $N>0$. The empty average is zero. The LD-residual genetic relationship matrix is the $N\times N$ matrix

$$\widetilde A=s^{-1}RR^\top.$$

This gives the normalized cross-product when $s>0$; when $s=0$ the definition gives the zero matrix.

## Related topics

- In the source's genotype application, $X$ is standardized and $P(j)$ selects earlier markers in a [physical window](window-bp.md): 100 kb for genotyped data or 500 kb for imputed data. The [orthogonality theorem](ld-residual-orthogonal.md) assumes $N>0$, standardization with divisor $N$, nondecreasing positions, selected predecessors within that window, invertible Gram matrices and $s>0$. It shows that each residual is orthogonal to every linear combination of its selected columns. None of these hypotheses is required to define $\widetilde A$.
- The [LD-residual GREML covariance](ld-residual-cov.md) is $\sigma_g^2\widetilde A+\sigma_e^2 I$ for input variance components. This is a covariance formula, not a result about the performance of a REML estimator.

## Sources

- A. Gusev, G. Bhatia, N. Zaitlen, B. J. Vilhjalmsson, D. Diogo, E. A. Stahl, et al., "Quantifying missing heritability at known GWAS loci", *PLoS Genetics* 9 (2013), e1003993, Methods sections "Variance-components model" and "Transformation by linear regression (LD-residual)", <https://doi.org/10.1371/journal.pgen.1003993> (PMC3873246).
