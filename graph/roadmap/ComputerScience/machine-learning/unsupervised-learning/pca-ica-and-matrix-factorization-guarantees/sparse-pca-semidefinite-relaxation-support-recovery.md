# Amini-Wainwright high-dimensional analysis of sparse PCA relaxations

For a $k$-sparse spike in dimension $p$, diagonal thresholding recovers the support with order $k^2\log(p-k)$ samples, the tuned semidefinite relaxation with order $k\log(p-k)$ when it has a rank-one solution, and no method succeeds below order $k\log(p-k)$ samples.

**Theorem (Amini–Wainwright).** Consider the spiked covariance model $\Sigma_p=\beta z^*z^{*\top}+\Gamma_p$, with $\beta>0$, $z^*\in\mathbb R^p$ a unit vector with exactly $k$ nonzero entries, each equal to $\pm1/\sqrt k$, supported on $S$, and $\Gamma_p=\operatorname{diag}(I_k,\Gamma_{p-k})$ in coordinates where $S=\{1,\dots,k\}$; observe $n$ i.i.d. samples $N(0,\Sigma_p)$ with sample covariance $\hat\Sigma$.

1. (diagonal thresholding; Proposition 1) Let $k=O(p^{1-\delta})$, $\delta\in(0,1)$. If $\lambda_{\max}(\Gamma_{p-k})\le1$, selecting the $k$ coordinates of largest sample variance recovers $S$ with probability tending to one when $n>\theta_uk^2\log(p-k)$. On the identity subclass $\Gamma_p=I_p$, it fails with probability tending to one when $n\le\theta_\ell k^2\log(p-k)$. Here $\theta_u,\theta_\ell>0$ are constants. The converse is not uniform over all $\Gamma_{p-k}$ (for $\Gamma_{p-k}=0$ thresholding succeeds for every $n\ge1$).
2. (SDP; Theorem 2) Assume $\Gamma_{p-k}$ satisfies $\|\Gamma_{p-k}^{1/2}\|_{\infty,\infty}=O(1)$ and $\lambda_{\max}(\Gamma_{p-k})\le\min\{1,\lambda_{\min}(\Gamma_{p-k})+\beta/8\}$, take the penalty $\rho_n=\beta/(2k)$ in

$$
\hat Z\in\arg\max_{Z\succeq0,\ \operatorname{tr}Z=1}\Big(\operatorname{tr}(\hat\Sigma Z)-\rho_n\sum_{i,j}|Z_{ij}|\Big),
$$

and let $k=O(\log p)$. Then (a) if $n/(k^2\log(p-k))$ exceeds a constant, the program has a rank-one solution with high probability; (b) there is $\theta_{\mathrm{crit}}$ such that if $n/(k\log(p-k))>\theta_{\mathrm{crit}}$ and a rank-one solution exists, its leading eigenvector has the correct signed support with probability tending to one.
3. (information-theoretic limit; Theorem 3) For $\Gamma_p=I_p$ and $(n,p,k)\to\infty$ with $n/(k\log(p-k))<(1+\beta)/\beta^2$, every method's error probability in recovering the signed support (identified up to a global sign, since $z^*$ and $-z^*$ give the same law) is at least $1/2$ for the worst-case $k$-sparse signed support; the source proves this for supports and signs drawn uniformly, which implies the worst-case statement.

## Expansion


For diagonal thresholding, compare the chi-square fluctuations of sample variances on and off the support with sharp upper and lower tail bounds. For the SDP with $\rho_n=\beta/(2k)$, construct a primal–dual witness: a rank-one primal candidate supported on $S$ with a dual certificate whose validity reduces to spectral-norm and entrywise bounds on Wishart-type matrices; the tuning is essential, since a penalty exceeding every off-diagonal entry yields a singleton-support solution. For the information-theoretic limit, apply Fano's inequality over a packing of signed supports with a uniform prior, bounding Kullback–Leibler divergences between spiked Gaussian models.

[Leading eigenspace of the sparse spiked covariance](sparse-spiked-covariance-leading-eigenspace.md) identifies the spike as the unique leading direction up to sign. [Chi-square error bounds for sparse PCA diagonal thresholding](sparse-pca-diagonal-threshold-chi-square-bounds.md) separates the two ways the sample variances can cross the threshold in the spiked identity model. The full thresholding success and converse arguments, the construction and verification of the SDP certificate, and the Fano lower bound remain to be supplied.

## Depends on

- [Hotelling's characterization of the principal axes](../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md)
- [Leading eigenspace of the sparse spiked covariance](sparse-spiked-covariance-leading-eigenspace.md)

## Proof depends on

- [Hotelling's characterization of the principal axes](../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md)
- [Chi-square error bounds for sparse PCA diagonal thresholding](sparse-pca-diagonal-threshold-chi-square-bounds.md)

## Sources

- A. A. Amini and M. J. Wainwright, *High-dimensional analysis of semidefinite relaxations for sparse principal components*, Annals of Statistics 37(5B) (2009), Proposition 1 and Theorems 2–3. <https://doi.org/10.1214/08-AOS664>
