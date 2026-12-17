# North's rule of thumb for EOF eigenvalue sampling error and mode mixing

For $N$ independent mean-zero Gaussian samples of a field whose covariance has a simple eigenvalue $\lambda_k$, the sample eigenvalue has asymptotic standard error $\lambda_k\sqrt{2/N}$ and the sample EOF picks up neighbor $j$ with first-order rms coefficient $\sqrt{\lambda_j\lambda_k/N}/|\lambda_k - \lambda_j|$; EOFs with unresolved gaps should not be interpreted separately.

**Setting.** Fix the dimension $p$ and a covariance matrix $\Sigma$. Let $x_1, \dots, x_N \in \mathbb{R}^p$ be independent $\mathcal{N}(0, \Sigma)$ vectors with known zero population mean, for instance the weighted vectors $W^{1/2} x$ of the [EOF construction](area-weighted-spherical-empirical-orthogonal-functions.md) formed from uncentered draws (the sample-centered rows used there are not independent). Let $\Sigma$ have eigenpairs $(\lambda_l, e_l)$ with $e_l$ orthonormal, and fix $k$ such that $\lambda_k > 0$ is a simple eigenvalue. Let $\hat\Sigma = \frac1N \sum_{t} x_t x_t^\top$. On the event that the eigenvalue of $\hat\Sigma$ nearest $\lambda_k$ is simple and separated from the others (an event whose probability tends to $1$), let $(\hat\lambda_k, \hat e_k)$ be that eigenpair, signed so that $e_k^\top \hat e_k \ge 0$; off this event use any fixed tie convention.

**Theorem.** As $N \to \infty$ with $p$ and $\Sigma$ fixed:

**1. Eigenvalue error.** $\sqrt N\,(\hat\lambda_k - \lambda_k)$ converges in distribution to $\mathcal{N}(0, 2\lambda_k^2)$, so the sampling error is

$$
\delta\lambda_k \approx \lambda_k \sqrt{\frac{2}{N}} .
$$

**2. Eigenvector mixing.** For every $j \ne k$, $\sqrt N\, e_j^\top(\hat e_k - e_k)$ converges in distribution to $\mathcal{N}\bigl(0,\ \lambda_j\lambda_k/(\lambda_k - \lambda_j)^2\bigr)$ (a point mass at $0$ when $\lambda_j = 0$). To first order,

$$
\hat e_k \approx e_k + \sum_{j \ne k} \frac{e_j^\top(\hat\Sigma - \Sigma)\,e_k}{\lambda_k - \lambda_j}\,e_j, \qquad \text{rms coefficient on } e_j \approx \frac{\sqrt{\lambda_j\lambda_k/N}}{|\lambda_k - \lambda_j|} .
$$

**North's rule.** For a neighbor $\lambda_j$ close to $\lambda_k$, $\sqrt{\lambda_j\lambda_k/N}$ is close to $\delta\lambda_k/\sqrt 2$, so the linearized mixing coefficient is of order $\delta\lambda_k/|\lambda_k - \lambda_j|$. When the sampling error $\delta\lambda_k$ is comparable to or larger than the gap to a neighboring eigenvalue, potentially large mixing is flagged throughout the cluster of unresolved eigenvalues, and those sample EOFs should not be interpreted separately. A two-mode picture (random rotation within a plane) applies only when the gaps from the pair to all other eigenvalues are much larger; three nearby eigenvalues such as $1 + \delta$, $1$, $1 - \delta$ with $\delta$ below the noise form a three-dimensional cluster. These are first-order rms estimates, not an exact finite-sample rotation law.

**Proof sketch.** First-order perturbation theory for a symmetric matrix with a simple eigenvalue gives $\hat\lambda_k - \lambda_k \approx e_k^\top(\hat\Sigma - \Sigma)e_k$ and the displayed eigenvector expansion. For Gaussian samples, $N\,\mathbb{E}\bigl[(\hat\Sigma - \Sigma)_{ab}(\hat\Sigma - \Sigma)_{cd}\bigr] = \Sigma_{ac}\Sigma_{bd} + \Sigma_{ad}\Sigma_{bc}$; in the eigenbasis this gives variance $2\lambda_k^2/N$ for the diagonal term and $\lambda_j\lambda_k/N$ for the off-diagonal term, and the multivariate central limit theorem with the delta method gives the limits.

**Hypotheses that matter.** Gaussianity gives these particular variances; other distributions change them through their fourth moments. If the mean is estimated, the centered scatter matrix $\sum_t (x_t - \bar x)(x_t - \bar x)^\top$ of Gaussian data has the law of a sum of $N - 1$ independent Gaussian outer products (by an orthogonal rotation of the sample index), so with the sample covariance normalized by $N - 1$ the same statements hold with $N$ replaced by $N - 1$. For serially correlated data, practitioners substitute an effective sample size such as the [AR(1) effective sample size](ar1-red-noise-and-effective-sample-size-for-climate-trends.md); that substitution is a heuristic, not part of the theorem.

## Depends on

- [Area-weighted spherical Empirical Orthogonal Functions (EOFs)](area-weighted-spherical-empirical-orthogonal-functions.md)

## Proof depends on

- [Area-weighted spherical Empirical Orthogonal Functions (EOFs)](area-weighted-spherical-empirical-orthogonal-functions.md)

## Sources

- G. R. North, T. L. Bell, R. F. Cahalan, and F. J. Moeng, Sampling Errors in the Estimation of Empirical Orthogonal Functions, Mon. Wea. Rev. 110 (1982), 699–706, [DOI:10.1175/1520-0493(1982)110<0699:SEITEO>2.0.CO;2](https://doi.org/10.1175/1520-0493%281982%29110%3C0699:SEITEO%3E2.0.CO;2)
