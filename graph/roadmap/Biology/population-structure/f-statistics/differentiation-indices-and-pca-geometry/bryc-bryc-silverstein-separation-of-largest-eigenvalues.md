# Bryc, Bryc and Silverstein's separation of the largest eigenvalues for genotype data from discrete subpopulations

For genotypes of $M$ individuals from $K$ well-differentiated subpopulations at $N$ markers, the uncentered sample covariance has $K$ eigenvalues of order $M$, while all others stay below $(1+F)/2$ after scaling.

Let $C$ be the $M \times N$ genotype matrix of $M = M_1 + \dots + M_K$ individuals from $K$ subpopulations at $N$ biallelic markers, with $C_{ij} \in \{0,1,2\}$ distributed as $P(C_{ij} = 0) = (1-p_r(j))^2 + F_{r,j}p_r(j)(1-p_r(j))$, $P(C_{ij} = 1) = 2p_r(j)(1-p_r(j))(1-F_{r,j})$, $P(C_{ij} = 2) = p_r(j)^2 + F_{r,j}p_r(j)(1-p_r(j))$ for individual $i$ in subpopulation $r$, entries independent given the frequencies, and $F = \sup_{r,j}F_{r,j} \in [0,1]$. Assume $M(N)/N \to d \ge 0$, $M_r(N)/M(N) \to c_r \gt 0$ with $M_r(N)$ nondecreasing and tending to infinity, $N \gt M \gt K$, the blocks are corners of infinite arrays, $m_{rs} = \lim_N N^{-1}\sum_jp_r(j)p_s(j)$ exist, and $Q = (\sqrt{c_rc_s}\,m_{rs})$ has full rank with eigenvalues $\lambda_1 \ge \dots \ge \lambda_K \gt 0$. Let $\Lambda_1 \ge \dots \ge \Lambda_M$ be the eigenvalues of $X_N = CC^\top/(\sqrt M + \sqrt N)^2$.

**Theorem (Bryc, Bryc and Silverstein, 2013).** As $N \to \infty$, almost surely

$$
\limsup_{N \to \infty}\Lambda_{K+1}(N) \le \frac{1+F}{2}, \qquad \Bigl(\frac{1}{\sqrt M} + \frac{1}{\sqrt N}\Bigr)^2\bigl(\Lambda_1,\dots,\Lambda_K\bigr) \to 4\,(\lambda_1,\dots,\lambda_K).
$$

Thus the $K$ largest eigenvalues are approximately $4MN\lambda_j/(\sqrt M + \sqrt N)^2$ and diverge, while the bulk stays below $(1+F)/2 \le 1$; hence for every fixed $\eta \gt 0$, almost surely, the number of eigenvalues of $X_N$ exceeding $(1+F)/2 + \eta$ equals $K$ for all large $N$. The theorem uses no centering or normalisation of $C$ and states no critical threshold for weak spikes; if $Q$ has rank $K' \lt K$, the bulk bound still holds but the remaining $K - K'$ eigenvalues are not located.

## Depends on

- [Principal component scores](../../../../Probability/linear-models-multivariate/principal-component-analysis/scores.md)
- [Marchenko–Pastur theorem for sample covariance matrices](../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)

## Proof depends on

- [Weyl's inequality for singular values](../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/weyl-s-inequality-for-singular-values/abs-singular-values-sub-le.md)
- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The genotype model with inbreeding parameters, the moment limits $m_{rs}$ and the matrix $Q$.
2. Decomposition of $C$ into its conditional mean, a finite-rank matrix built from the allele frequencies, plus an independent-entry noise matrix with variances at most $(1+F)/2$.
3. A bound on the largest singular value of the noise matrix and Weyl-type perturbation inequalities for singular values, giving both statements.

## Sources

- [Bryc, Bryc and Silverstein, *Separation of the largest eigenvalues in eigenanalysis of genotype data from discrete subpopulations*, Theoretical Population Biology (2013)](https://doi.org/10.1016/j.tpb.2013.08.004)
