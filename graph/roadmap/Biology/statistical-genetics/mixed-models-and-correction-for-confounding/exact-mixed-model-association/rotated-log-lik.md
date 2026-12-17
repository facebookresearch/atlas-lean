# Log-likelihood of the linear mixed model in rotated coordinates

Let $d, \tilde y \in
\mathbb{R}^n$ (the eigenvalues of a relatedness matrix and the rotated phenotypes), let $\tilde X$
be a real $n \times p$ matrix (the rotated design), $b \in \mathbb{R}^p$ (the fixed effects), and
$\lambda$ and $\tau$ real numbers (the variance ratio and the residual precision). The rotated
log-likelihood is

$$\ell(\lambda, b, \tau) = \frac n2 \log\frac{\tau}{2\pi} - \frac12 \sum_{i=1}^n
\log(\lambda d_i + 1) - \frac\tau2 \sum_{i=1}^n
\frac{(\tilde y_i - (\tilde X b)_i)^2}{\lambda d_i + 1}.$$

It is meant for $\tau > 0$ and every $\lambda d_i + 1 > 0$. Otherwise a quotient by $0$ is $0$, and
the logarithm of a real $x$ is $\log |x|$, with $\log 0 = 0$.

## Sources

- introduced here, for the method of X. Zhou and M. Stephens, "Genome-wide efficient mixed-model analysis for association studies", Nature Genetics 44(7) (2012), 821–824, doi:10.1038/ng.2310, which computes exact Wald and likelihood-ratio statistics after one eigendecomposition of the relatedness matrix (Introduction and Results of the author manuscript PMC3386377, the version read); its derivation, in their Online Methods, was not read.
