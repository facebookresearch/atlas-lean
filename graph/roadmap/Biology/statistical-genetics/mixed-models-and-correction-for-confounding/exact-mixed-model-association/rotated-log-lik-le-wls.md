# For a fixed variance ratio, weighted least squares and the mean squared residual maximize

Let $K$ be a real positive semidefinite $n \times n$ matrix with $K = U \operatorname{diag}(d)
U^\top$ for a real $n \times n$ matrix $U$ with $U^\top U = I_n$ and $d \in \mathbb{R}^n$, let
$\lambda \ge 0$, let $X$ be a real $n \times p$ matrix of full column rank (for instance $[W\ x]$)
and let $y \in \mathbb{R}^n$ be outside the column space of $X$. Put $\tilde y = U^\top y$,
$\tilde X = U^\top X$, $w_i = \lambda d_i + 1$ and $\Omega = \operatorname{diag}(w_i^{-1})$, let
$\hat b = (\tilde X^\top \Omega \tilde X)^{-1} \tilde X^\top \Omega \tilde y$ be the weighted
least-squares estimate with weights $w_i^{-1}$, and
$\mathrm{RSS}_w = \sum_i (\tilde y_i - (\tilde X \hat b)_i)^2 / w_i$ its weighted residual sum of
squares. Then:

* $\mathrm{RSS}_w > 0$;
* $\hat b$ is the generalized least-squares estimate $(X^\top V^{-1} X)^{-1} X^\top V^{-1} y$ of
  every linear mixed model with relatedness matrix $K$ and covariance $V = \sigma_g^2 K +
  \sigma_e^2 I_n$, where $\sigma_e^2 > 0$ and $\sigma_g^2 = \lambda \sigma_e^2$;
* for all $b \in \mathbb{R}^p$ and $\tau > 0$, the rotated log-likelihood
  $\ell(\lambda, b, \tau) = \frac n2 \log\frac{\tau}{2\pi} - \frac12 \sum_i \log w_i -
  \frac\tau2 \sum_i (\tilde y_i - (\tilde X b)_i)^2 / w_i$ satisfies
  $\ell(\lambda, b, \tau) \le \ell(\lambda, \hat b, \hat\tau)$ with $\hat\tau = n / \mathrm{RSS}_w$,
  that is $\hat\tau^{-1} = \mathrm{RSS}_w / n$, and equality holds exactly when $b = \hat b$ and
  $\tau = \hat\tau$.

## Sources

- derived here, for the method of X. Zhou and M. Stephens, "Genome-wide efficient mixed-model analysis for association studies", Nature Genetics 44(7) (2012), 821–824, doi:10.1038/ng.2310, which computes exact Wald and likelihood-ratio statistics after one eigendecomposition of the relatedness matrix (Introduction and Results of the author manuscript PMC3386377, the version read); its derivation, in their Online Methods, was not read.
