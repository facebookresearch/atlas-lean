# Koltchinskii-Gine convergence of empirical kernel spectra (kernel PCA)

The spectrum of the normalized kernel Gram matrix with its diagonal removed converges almost surely to the spectrum of the integral operator exactly when that operator is Hilbert–Schmidt, which justifies kernel PCA.

**Theorem (Koltchinskii–Giné).** Let $(S,\mathcal S,P)$ be a probability space, $h:S\times S\to\mathbb R$ a symmetric measurable kernel defining the integral operator $Hf(x)=\int h(x,y)f(y)\,dP(y)$ on $L_2(P)$, assumed compact, and let $X_1,X_2,\dots$ be i.i.d. with law $P$. Let $\tilde H_n=\big(n^{-1}h(X_i,X_j)\big)_{i,j\le n}$ and $H_n$ the matrix $\tilde H_n$ with its diagonal set to zero. For self-adjoint compact operators let $\lambda(\cdot)$ denote the spectrum arranged as a sequence (positive eigenvalues decreasing, negative increasing, padded with zeros), and $\delta_2$ the $\ell_2$ rearrangement distance between such sequences.

1. (strong law) $\delta_2\big(\lambda(H_n),\lambda(H)\big)\to0$ almost surely if and only if $H$ is Hilbert–Schmidt, i.e. $\int\!\!\int h^2\,dP\,dP<\infty$.
2. (central limit theorem) Under the source's summability conditions on the eigenvalues and eigenfunctions of $H$, for a simple nonzero eigenvalue $\mu$ of $H$ with eigenfunction $\phi$, the corresponding eigenvalue $\lambda_n$ of the diagonal-free matrix $H_n$ satisfies $\sqrt n(\lambda_n-\mu)\Rightarrow N\big(0,\operatorname{Var}(\mu\phi(X)^2)\big)$, jointly Gaussian over finitely many simple eigenvalues. At an eigenvalue of multiplicity $m>1$ the limit is not Gaussian in general: the $m$ scaled eigenvalues converge to the ordered eigenvalues of a Gaussian random $m\times m$ matrix (as in the source's block statement). The same limits hold for the matrix $\tilde H_n$ that keeps the diagonal provided $\int h(x,x)^2\,dP(x)<\infty$, since then $\|\tilde H_n-H_n\|=\max_i|h(X_i,X_i)|/n=o(n^{-1/2})$ almost surely; without a condition on the evaluated diagonal they can fail (with $h=1$ off the diagonal and $h(x,x)=x^{-2}$ on uniform $(0,1)$, the top eigenvalue of $\tilde H_n$ diverges).

## Expansion

Approximate $h$ in $L_2(P\otimes P)$ by finite-rank kernels from its spectral expansion, and for finite-rank kernels show convergence of the matrix spectrum by the strong law for the Gram matrix of the eigenfunctions. Control the remainder by the Hoffman–Wielandt inequality and a strong law for degenerate U-statistics, which needs the Hilbert–Schmidt condition (and explains why the diagonal is removed). For necessity, show divergence of the sum of squared matrix eigenvalues when $\int\!\int h^2=\infty$. For the CLT, linearize simple eigenvalues by perturbation theory; at multiple eigenvalues the perturbation acts through the restriction of a Gaussian matrix to the eigenspace.

## Depends on

- [The kernel PCA eigenvalue equation in coefficient form](../../../../Probability/linear-models-multivariate/kernel-principal-component-analysis/gram-mul-vec-eq-of-cov-op-eq-smul.md)

## Proof depends on

- [The kernel PCA eigenvalue equation in coefficient form](../../../../Probability/linear-models-multivariate/kernel-principal-component-analysis/gram-mul-vec-eq-of-cov-op-eq-smul.md)
- [Hájek projection of a U-statistic](../../../../Probability/nonparametric-survival/u-statistics/hajek-projection.md)

## Sources

- V. Koltchinskii and E. Giné, *Random matrix approximation of spectra of integral operators*, Bernoulli 6(1) (2000), main theorems on almost sure convergence and asymptotic normality. <https://doi.org/10.2307/3318636>
