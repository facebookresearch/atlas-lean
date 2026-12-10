# Studentization with a consistent covariance estimator

Let $T_L$ be random vectors in $\mathbb R^k$ and $\tau \in \mathbb R^k$ with $\sqrt L(T_L - \tau) \to \mathcal N(0, V)$ in distribution, $V$ positive definite, and let $\hat V_L$
be random symmetric matrices with $\hat V_L \to V$ in probability. Then $\hat V_L$ is positive definite with probability tending to $1$, since the positive definite matrices form an open set,
and, with $\hat V_L^{-1/2}$ defined arbitrarily (for instance as $I_k$) when $\hat V_L$ is not positive definite,

$$\hat V_L^{-1/2} \sqrt L (T_L - \tau) \longrightarrow \mathcal N(0, I_k) \quad \text{in distribution},$$

because $\hat V_L^{-1/2} \to V^{-1/2}$ in probability by [continuous mapping](../../statistical-estimation/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md) ($A \mapsto A^{-1/2}$ is continuous on
positive definite matrices), and [Slutsky's theorem for a random matrix](slutsky-s-theorem-for-a-random-matrix-times-a-random-vector.md) converging in probability to a constant matrix
multiplying a random vector converging in distribution gives the limit $V^{-1/2} \mathcal N(0, V) = \mathcal N(0, I_k)$; for $k = 1$ this is the
[scalar-multiple form of Slutsky's theorem](../../statistical-estimation/asymptotic-normality-of-maximum-likelihood/smul-of-tendsto-in-measure-const.md). The central limit theorem for $T_L$ and the consistency of $\hat V_L$ are hypotheses; for dependent loci they are not
implied by mixing without separate theorems. When $T_L$ is the mean of $B$ independent, identically distributed block means $z_b$ of $m$ loci each ($L = mB$, $B \to \infty$), $V = m \operatorname{Cov}(z_1)$
and $\hat V_L = L\, V_{\mathrm{jack}}$ is consistent for it by the [scaled block-jackknife consistency](../../statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/ae-tendsto-card-smul-jack-cov.md), which gives block-jackknife $Z$-scores.

## Proof depends on

- [Continuous mapping for convergence in probability to a constant](../../statistical-estimation/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md)
- [Slutsky's theorem for a random matrix times a random vector](slutsky-s-theorem-for-a-random-matrix-times-a-random-vector.md)

## Related topics

- [Slutsky's theorem (scalar-multiple form)](../../statistical-estimation/asymptotic-normality-of-maximum-likelihood/smul-of-tendsto-in-measure-const.md)
- [Strong consistency of the scaled block jackknife covariance](../../statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/ae-tendsto-card-smul-jack-cov.md)

## Expansion

**Keep the estimator in the positive definite cone with high probability.** Let $m_V=\lambda_{\min}(V)>0$. For a symmetric matrix $A$ with $\lVert A-V\rVert_{\mathrm{op}}<m_V/2$, the quadratic form of $A$ on unit vectors is bounded below by $m_V/2$. Thus this neighborhood consists of positive definite matrices, and convergence in probability to $V$ makes $\hat V_L$ belong to it with probability tending to one.

**Justify the matrix map and its measurability.** For positive definite $A$, take $A^{-1/2}$ to be the inverse of the unique symmetric positive definite square root. Use the piecewise map $F(A)=A^{-1/2}$ there and $F(A)=I_k$ otherwise, on the space of real symmetric matrices. The [whitening matrix](../../linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/whitening.md) uses the same inverse square root on the positive definite cone but extends it by zero, not by $I_k$.

A proof must establish continuity of the matrix inverse square root, not just scalar continuity. In the neighborhood above, enclose all spectra in the fixed compact interval $[m_V/2,\lVert V\rVert_{\mathrm{op}}+m_V/2]$. Approximate $x\mapsto x^{-1/2}$ uniformly there by polynomials. For symmetric matrices, orthogonal diagonalization bounds the operator-norm error by the scalar approximation error on that interval. Use continuity of polynomial matrix maps and the uniform bound to obtain continuity at $V$. The same local argument at every positive definite matrix gives continuity on the open cone; pasting with the constant on its Borel complement makes $F$ measurable. No continuity at the cone boundary is required.

**Apply continuous mapping and the matrix–vector Slutsky theorem.** Use continuity at $V$ to get $F(\hat V_L)\to V^{-1/2}$ in probability. For each $L$ the estimator and statistic are on the same sample space. Their independence is not needed because the limiting matrix is deterministic. For $Z\sim\mathcal N(0,V)$ the deterministic linear transform $V^{-1/2}Z$ is Gaussian with covariance $V^{-1/2}V(V^{-1/2})^{\mathsf T}=I_k$; coordinatewise scaling alone need not remove cross-covariances. This is an asymptotic whitening argument, not a finite-sample Gaussian claim or an extension to singular $V$ or growing $k$.

## Sources

- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998), Lemma 2.8 (Slutsky).
- N. J. Higham and L. Lin, [*Matrix Functions: A Short Course*](https://eprints.maths.manchester.ac.uk/2067/1/paper.pdf), MIMS EPrint 2013.73, November 20, 2013 version, §3.1.6 (p. 7), §3.2, Theorem 3.4 (pp. 7–8), and §4.5 (pp. 11–12), for principal roots and powers, similarities and eigenvalues, and the deterministic Gaussian square-root construction. These are matrix-function ingredients, not a studentization or estimator-consistency result.
- J. Shao, [Stat 609, Lecture 21](https://pages.stat.wisc.edu/~shao/stat609/stat609-21.pdf), University of Wisconsin–Madison, 2015, slides 1–2 and 4, for continuous mapping, scalar Slutsky with a constant limit, and the scalar example with estimated variance. The matrix–vector step uses the graph prerequisite above.
