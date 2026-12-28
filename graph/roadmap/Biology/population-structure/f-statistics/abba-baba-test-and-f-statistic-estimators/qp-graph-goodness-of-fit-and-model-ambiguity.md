# Goodness of fit of a qpGraph model and its limits

Let $n\ge2$ populations be given, one of them a base population $O$, and let $\hat f\in\mathbb R^q$, $q=\binom n2$, be the vector of basis f-statistics $f_3(O;X_i,X_j)$ over the $q$ index pairs $1\le i\le j\le n-1$ of the other populations $X_1,\ldots,X_{n-1}$; each is the basis $f_4$-statistic $f_4(O,X_i;O,X_j)$. Fix an admixture-graph topology and its admixture proportions, so that the expected basis vector is linear in the drift lengths $\ell\in\mathbb R^p$: it equals $B\ell$ for the qpGraph [design matrix](../../admixture-graph-models/fitting-admixture-graphs-by-least-squares/design-matrix.md) $B\in\mathbb R^{q\times p}$ of full column rank $p<q$. Let $Q$ be a positive definite $q\times q$ matrix and $S_1(g)=-\frac12(g-\hat f)^{\mathsf T}Q^{-1}(g-\hat f)$ the [qpGraph score](../../admixture-graph-models/fitting-admixture-graphs-by-least-squares/score-s1.md).

**Exact Gaussian core.** If $\hat f\sim\mathcal N(B\ell_0,Q)$ for some $\ell_0\in\mathbb R^p$, then

$$-2\max_{\ell\in\mathbb R^p}S_1(B\ell)=\min_{\ell\in\mathbb R^p}(\hat f-B\ell)^{\mathsf T}Q^{-1}(\hat f-B\ell)\sim\chi^2_{q-p},$$

the [chi-square law of the Gaussian projection statistic](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/map-gauss-proj-stat-multivariate-gaussia.md) with $V=Q$, $T=\operatorname{range}B$ and codimension $q-\operatorname{rank}B=q-p$. The maximum is over all real $\ell$; when the nonnegativity constraint $\ell\ge0$ of qpGraph is active at the optimum, the constrained statistic is not covered and is in general not chi-square. The admixture proportions are held fixed: optimizing them as well makes the model nonlinear and is outside this statement.

**Asymptotic version.** If $\sqrt L(\hat f_L-B\ell_0)\to\mathcal N(0,V)$ in distribution with $V$ positive definite, and $\hat Q_L$ are covariance estimates with $L\hat Q_L\to V$ in probability, then the statistic computed with $Q=\hat Q_L$ converges in distribution to $\chi^2_{q-p}$.

**Model ambiguity.** A good fit does not identify the graph: two drift models that are [f-equivalent](../centred-population-covariance-and-f-statistics/f-equivalence-classes-of-drift-models.md) have equal f-statistics, hence the same expected basis vector and the same distribution of the fit statistic, even when their topologies differ.

## Depends on

- [Chi-square law of the Gaussian projection statistic](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/map-gauss-proj-stat-multivariate-gaussia.md)
- [The qpGraph score S1](../../admixture-graph-models/fitting-admixture-graphs-by-least-squares/score-s1.md)
- [qpGraph design matrix of basis f4 statistics](../../admixture-graph-models/fitting-admixture-graphs-by-least-squares/design-matrix.md)
- [Which drift models have the f-statistics of a star tree](../centred-population-covariance-and-f-statistics/f-equivalence-classes-of-drift-models.md)
- [Admixture-graph drift model](../patterson-s-f-statistics/drift-model.md)
- [f2 statistic](../patterson-s-f-statistics/f2.md)
- [f3 statistic](../patterson-s-f-statistics/f3.md)
- [f4 statistic](../patterson-s-f-statistics/f4.md)
- [f3 as a special case of f4](../patterson-s-f-statistics/f3-eq-f4.md)
- [Per-locus f3 form](../basis-theorem-for-f-statistics/f3-form.md)
- [Patterson's f3 basis spans the f-statistic space](../basis-theorem-for-f-statistics/span-f3-form.md)
- [Linear independence of Patterson's f3 basis](../basis-theorem-for-f-statistics/linear-independent-f3-form.md)
- [Predicted f4 statistics are linear in the edge lengths](../../admixture-graph-models/fitting-admixture-graphs-by-least-squares/f4-eq-design-matrix-mul-vec.md)
- [Maximizer of the score S1 over nonnegative edge lengths](../../admixture-graph-models/fitting-admixture-graphs-by-least-squares/is-constrained-maximizer.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Multivariate normal distribution](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Chi-square distribution](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)
- [Gaussian projection statistic](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/gauss-proj-stat.md)

## Proof depends on

- [Chi-square limit of the qpWave rank statistic for independent blocks](chi-square-limit-of-the-qpwave-rank-statistic.md)
- [Basis independence of the qpGraph score S1](../../admixture-graph-models/fitting-admixture-graphs-by-least-squares/score-s1-basis-change.md)
- [Multivariate central limit theorem with a constructed limit](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/exists-tendsto-in-distribution-inv-sqrt.md)
- [Studentization with a consistent covariance estimator](../../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/studentization-for-an-explicitly-supplied-depend.md)
- [Jackknife covariance as a scaled sample covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/jack-cov-eq.md)
- [Strong consistency of the scaled block jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/ae-tendsto-card-smul-jack-cov.md)
- [Gaussian projection statistic as the minimal residual quadratic form](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/gauss-proj-stat-eq-i-inf.md)
- [The inverse of a positive definite matrix is positive definite](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md)
- [Closed-form solution of the qpGraph normal equations](../../admixture-graph-models/fitting-admixture-graphs-by-least-squares/normal-eq-gls.md)
- [Solutions of the normal equations maximize the score S1](../../admixture-graph-models/fitting-admixture-graphs-by-least-squares/score-s1-le-of-normal-eq.md)
- [Regularity of operator inversion at an isomorphism](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/regularity-of-operator-inversion.md)
- [Slutsky's theorem for a random matrix times a random vector](../../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/slutsky-s-theorem-for-a-random-matrix-times-a-random-vector.md)
- [Continuous mapping theorem on a Polish space](../../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md)
- [One-edge example where the nonnegativity constraint is active](../../admixture-graph-models/fitting-admixture-graphs-by-least-squares/is-constrained-maximizer-one-neg.md)
- [Gaussian (normal) distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Population frequencies are square integrable](../patterson-s-f-statistics/mem-lp-freq.md)
- [f3 in terms of f2](../patterson-s-f-statistics/f3-eq-f2.md)
- [f4 in terms of f2](../patterson-s-f-statistics/f4-eq-f2.md)
- [Lineage weights of the three-population star tree](../centred-population-covariance-and-f-statistics/star-weight.md)
- [Lineage weights of the three-population admixture model](../centred-population-covariance-and-f-statistics/admix-weight.md)
- [Edge lengths of the star tree matching an admixture model](../centred-population-covariance-and-f-statistics/star-len.md)
- [Star tree and admixture model have equal f2](../centred-population-covariance-and-f-statistics/f2-star-eq-f2-admix.md)
- [In the drift model a nonnegative f3 does not rule out admixture](../negative-f3-as-a-test-of-admixture/exists-admix-star-f3-nonneg.md)

## Sources

- R. Maier, P. Flegontov, O. Flegontova, U. Isildak, P. Changmai, D. Reich, *On the limits of fitting complex models of population history to f-statistics*, eLife 12 (2023), e85492, <https://reich.hms.harvard.edu/sites/reich.hms.harvard.edu/files/inline-files/elife-85492-v2.pdf> (definitions: the score of equation (3) with $k(k+1)/2$ basis $f_3$-statistics for $k$ populations besides the outgroup, block-jackknife covariance, nonnegative drift weights fitted by quadratic programming; many topologies fit equally well).
