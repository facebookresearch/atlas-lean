# Asymptotic chi-square for minimum-distance rank statistics

Let $F\in\mathbb R^{n\times r}$ have rank exactly $k$, where $0\le k<\min(n,r)$. For positive integers $L$, let $\widehat F_L$ be random real $n\times r$ matrices and $\widehat V_L$ random real symmetric $nr\times nr$ matrices. Let $V$ be symmetric positive definite. With $\operatorname{vec}$ stacking columns, assume

$$
Z_L=\sqrt L\,\operatorname{vec}(\widehat F_L-F)\xrightarrow{d}\mathcal N(0,V),
\qquad \widehat V_L\xrightarrow{P}V.
$$

On $E_L=\{\widehat V_L\text{ is positive definite}\}$ define the minimum-distance rank statistic by

$$
D_L=L\,q_k(\widehat F_L,\widehat V_L^{-1})
=L\min_{\operatorname{rank}G\le k}
\operatorname{vec}(\widehat F_L-G)^{\mathsf T}\widehat V_L^{-1}\operatorname{vec}(\widehat F_L-G),
$$

where $q_k$ is the [squared weighted distance](weighted-distance-to-bounded-rank-matrices.md). On $E_L^c$ take any measurable real value, for example zero. This includes using a fixed replacement for a singular inverse whenever it gives a measurable finite minimum. The convention covers invertible but indefinite estimates too.

For each $\varepsilon>0$, with probability tending to one, $E_L$ holds, the minimum is attained and **every** minimizer has rank $k$ and Frobenius distance less than $\varepsilon$ from $F$.

Let $T$ be the vectorization of the [tangent space at $F$](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/tangent-space.md) and let $S(V,T,z)$ be the [Gaussian projection statistic](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/gauss-proj-stat.md). Write $D_L^0=L\,q_k(\widehat F_L,V^{-1})$. Then

$$
D_L-D_L^0\xrightarrow{P}0,\qquad
D_L^0-S(V,T,Z_L)\xrightarrow{P}0,\qquad
D_L\xrightarrow{d}\chi^2_{(n-k)(r-k)}.
$$

For $k=0$, $F=0$ and the only feasible matrix is zero. On $E_L$ the statistic is the Wald statistic $L\operatorname{vec}(\widehat F_L)^{\mathsf T}\widehat V_L^{-1}\operatorname{vec}(\widehat F_L)$, with limiting law $\chi^2_{nr}$. The case of [rank greater than $k$](consistency-of-the-minimum-distance-rank-test.md) is a separate consistency result.

## Remarks

The source's claims beyond the statement above.

- Portier and Delyon (2013 preprint, pp. 1–2, (1)–(4), (7); §3.3, Proposition 10, p. 12) give the chi-square limit for their minimum over matrices of rank **equal** to the tested rank. They take at most as many rows as columns and list positive tested ranks in (4). Their formula does not specify values for non-positive-definite estimates.
- Shapiro, Xie and Zhang (2021, §§II–III, pp. 2540–2541, (7)–(8) and Theorem III.1; Appendix, (34)–(37), p. 2550) give the tangent projection expansion and residual law for Euclidean least squares on a model that is a $C^2$ manifold near the true point. Their error coordinates are independent; after scaling, each converges in law to a centred normal with the same positive variance. They estimate a scalar variance and allow a local deterministic drift, yielding a possibly noncentral law. Here the joint central limit theorem is assumed directly and the weight uses a full covariance estimate.

## Depends on

- [Squared weighted distance: attainment, localization and uniform weight bounds](weighted-distance-to-bounded-rank-matrices.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Vectorization of a matrix](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/vec.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Inverse of a square matrix](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)
- [Tangent space to a fixed-rank matrix locus](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/tangent-space.md)
- [Gaussian projection statistic](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/gauss-proj-stat.md)
- [Multivariate normal distribution](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Chi-square distribution](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [The inverse of a positive definite matrix is positive definite](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md)
- [Continuous mapping for convergence in probability to a constant](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md)
- [Convergence in distribution implies boundedness in probability](../../../../Probability/convergence-of-measures/exists-forall-measure-lt-norm-le-of-tend.md)
- [Local manifold structure of the rank-$k$ matrix locus](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/exists-local-graph.md)
- [Tangent cone of the rank-at-most-$k$ locus](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/tangent-cone-at-set-of-rank-le.md)
- [Dimension of the tangent space](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/finrank-tangent-space.md)
- [Local quadratic approximation at the fixed weight $V^{-1}$](local-quadratic-approximation-of-the-distance-to.md)
- [Projection statistic as the minimum of the residual quadratic form](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/gauss-proj-stat-eq-i-inf.md)
- [Continuous mapping theorem on a Polish space](../../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md)
- [Chi-square law of the Gaussian projection statistic](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/map-gauss-proj-stat-multivariate-gaussia.md)
- [Vanishing perturbations preserve convergence in distribution](../../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/vanishing-perturbations-in-distribution.md)
- [Rank zero is equivalent to the zero matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-eq-zero-iff.md)
- [Gaussian projection statistic for the zero subspace](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/gauss-proj-stat-bot.md)

## Sources

- The rank-at-most result with a consistent symmetric covariance estimate, including the exceptional-event convention and rank zero, is derived here.
- F. Portier and B. Delyon, *Bootstrap Testing of the Rank of a Matrix via Least Squared Constrained Estimation*, [arXiv:1301.0768v1](https://arxiv.org/abs/1301.0768v1) (2013), (1)–(4), (7) and Proposition 10, for the vectorization, normalization and exact-rank comparison only.
- A. Shapiro, Y. Xie and R. Zhang, [*Goodness-of-Fit Tests on Manifolds*](https://par.nsf.gov/servlets/purl/10275171), IEEE Transactions on Information Theory 67(4) (2021), pp. 2541 and 2550, Theorem III.1 and (34)–(37), for the Euclidean comparison only.
