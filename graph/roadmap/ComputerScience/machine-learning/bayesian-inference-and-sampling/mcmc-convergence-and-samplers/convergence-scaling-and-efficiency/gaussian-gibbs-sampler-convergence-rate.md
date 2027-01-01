# Convergence rate of the Gibbs sampler for Gaussian targets

For a Gaussian target, the deterministic-scan Gibbs sampler is a Gaussian autoregression whose matrix is the Gauss-Seidel iteration matrix of the precision, and its convergence rate is that matrix's spectral radius.

**Theorem (Amit; Roberts–Sahu).** Let $\pi=N(\mu,Q^{-1})$ on $\mathbb{R}^d$ with $Q$ symmetric positive definite, partitioned into blocks $1,\dots,s$, and write $Q=L+D+U$ with $D$ block diagonal, $L$ strictly block lower triangular and $U=L^\top$. One sweep of the deterministic-scan Gibbs sampler updating blocks $1,\dots,s$ in order satisfies

$$
X_{t+1}-\mu=B\,(X_t-\mu)+\varepsilon_{t+1},\qquad B=-(D+L)^{-1}U,
$$

with $(\varepsilon_t)_{t\ge1}$ i.i.d. centred Gaussian, $\varepsilon_{t+1}$ independent of $X_t$, and $\rho(B)<1$. Then:

1. the spectral radius of the sweep operator on the mean-zero subspace of $L^2(\pi)$ equals $\rho(B)$;
2. if $X_0\sim N(m,Q^{-1})$, then $X_t\sim N(\mu+B^t(m-\mu),Q^{-1})$, so $\|\mathcal{L}(X_t)-\pi\|_{TV}=2\Phi\bigl(\tfrac12\|Q^{1/2}B^t(m-\mu)\|\bigr)-1$, and $\lim_t\|\mathcal{L}(X_t)-\pi\|_{TV}^{1/t}=\rho(B)$ whenever $m-\mu$ has a nonzero component in the generalized eigenspaces of $B$ for eigenvalues of modulus $\rho(B)$ (in particular for Lebesgue-almost every $m$).

Starting at $\pi$, or at $N(m,Q^{-1})$ with a mean $m$ for which $m-\mu$ lies in a $B$-invariant subspace associated with smaller eigenvalues, gives faster decay when $\rho(B)>0$; the rate $\rho(B)$ is the worst case and the generic one. For block diagonal $Q$ it is already $0$. $B$ is the iteration matrix of block Gauss–Seidel for $Qx=b$.

## Expansion

Compute the Gaussian full conditional of each block, $x_i\mid x_{-i}\sim N\bigl(\mu_i-Q_{ii}^{-1}\sum_{j\ne i}Q_{ij}(x_j-\mu_j),Q_{ii}^{-1}\bigr)$, and compose them over a sweep to obtain the autoregression; show $\rho(B)<1$ by the Gauss–Seidel convergence theorem for positive definite $Q$. Since $\pi$ is invariant, a Gaussian start with covariance $Q^{-1}$ keeps covariance $Q^{-1}$, which gives the explicit law of $X_t$ and the total-variation formula for two Gaussians with equal covariance; take $t$-th roots using $\|B^tv\|^{1/t}\to\rho(B)$ for generic $v$. For part 1, show that the sweep operator maps polynomials of degree at most $k$ to themselves with spectrum consisting of products of $0,1,\dots,k$ eigenvalues of $B$, and use density of polynomials in $L^2(\pi)$.

## Depends on

- [Gibbs sampling leaves the target stationary](../../markov-chain-monte-carlo/invariant-gibbs-kernel.md)

## Proof depends on

- [Gibbs sampling leaves the target stationary](../../markov-chain-monte-carlo/invariant-gibbs-kernel.md)

## Sources

- G. O. Roberts and S. K. Sahu, *Updating schemes, correlation structure, blocking and parameterization for the Gibbs sampler*, Journal of the Royal Statistical Society Series B 59(2) (1997), 291–317, <https://doi.org/10.1111/1467-9868.00070>.
- Y. Amit, *On rates of convergence of stochastic relaxation for Gaussian and non-Gaussian distributions*, Journal of Multivariate Analysis 38(1) (1991), 82–99, <https://doi.org/10.1016/0047-259X(91)90033-X>.
