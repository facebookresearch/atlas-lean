# A zero weighted residual sum of squares means an exact fit, and then no maximizer exists

Let $K$ be a real positive semidefinite $n \times n$ matrix with $K = U \operatorname{diag}(d)
U^\top$ for a real $n \times n$ matrix $U$ with $U^\top U = I_n$ and $d \in \mathbb{R}^n$, let
$X$ be a real $n \times p$ matrix of full column rank and $y \in \mathbb{R}^n$. Put
$\tilde y = U^\top y$, $\tilde X = U^\top X$ and, for each real $\lambda$,
$w_i(\lambda) = \lambda d_i + 1$, $\Omega_\lambda = \operatorname{diag}(w_i(\lambda)^{-1})$, the
weighted least-squares estimate
$\hat b(\lambda) = (\tilde X^\top \Omega_\lambda \tilde X)^{-1} \tilde X^\top \Omega_\lambda
\tilde y$ and
$\mathrm{RSS}_w(\lambda) = \sum_i (\tilde y_i - (\tilde X \hat b(\lambda))_i)^2 / w_i(\lambda)$.
Then:

* $\mathrm{RSS}_w(\lambda) = 0$ for some $\lambda \ge 0$ if and only if $y$ is in the column space
  of $X$;
* $\mathrm{RSS}_w(\lambda) = 0$ for every $\lambda \ge 0$ if and only if $y$ is in the column space
  of $X$;
* if $n \ge 1$ and $y = X b_0$, then for every $\lambda \ge 0$ the rotated log-likelihood
  $\ell(\lambda, b, \tau) = \frac n2 \log\frac{\tau}{2\pi} - \frac12 \sum_i \log w_i(\lambda) -
  \frac\tau2 \sum_i (\tilde y_i - (\tilde X b)_i)^2 / w_i(\lambda)$ satisfies
  $\ell(\lambda, b_0, \tau) \to +\infty$ as $\tau \to +\infty$, and no $b \in \mathbb{R}^p$ and
  $\tau > 0$ maximize $\ell(\lambda, \cdot, \cdot)$ over $\mathbb{R}^p \times (0, \infty)$.

## Sources

- derived here, for the method of X. Zhou and M. Stephens, "Genome-wide efficient mixed-model analysis for association studies", Nature Genetics 44(7) (2012), 821–824, doi:10.1038/ng.2310, which computes exact Wald and likelihood-ratio statistics after one eigendecomposition of the relatedness matrix (Introduction and Results of the author manuscript PMC3386377, the version read); its derivation, in their Online Methods, was not read.
