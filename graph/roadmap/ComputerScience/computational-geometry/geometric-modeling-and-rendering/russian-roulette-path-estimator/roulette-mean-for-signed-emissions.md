# Mean of the roulette visit sum for signed emissions

Consider [finite-state roulette](finite-state-roulette-termination.md) from
$i\in S$ with $S$ finite, stop probabilities $0 < q_x < 1$, stochastic matrix
$P$, and move probabilities $Q_{xy}=(1-q_x)P_{xy}$. Let $T$ be a nonnegative real matrix on
$S\times S$ with $P_{xy} > 0$ whenever $T_{xy} > 0$. Let $E\in\mathbb R^S$ be
any real emission vector, allowing both signs.

On a completed path $x_0=i,\ldots,x_N$ of positive probability, set

$$
W_0=1,\qquad W_{k+1}=W_k\frac{T_{x_k x_{k+1}}}{Q_{x_k x_{k+1}}}
\quad(0\le k < N),\qquad Z=\sum_{k=0}^N W_k E_{x_k}.
$$

Every traversed edge has positive $Q_{xy}$. The sum counts each visit,
including repeats and the stopping state. Immediate stopping gives $Z=E_i$.

Write $\rho$ for the largest modulus of the complex eigenvalues of a matrix
and $\mathbb E_i$ for expectation from $i$. If $\rho(T) < 1$, then $I=E+TI$
has a unique solution $I\in\mathbb R^S$ and $Z$ is unbiased for its $i$th
coordinate. In particular,

$$
\mathbb E_i |Z| < \infty,\qquad
\mathbb E_i Z=I_i=\sum_{k=0}^{\infty}(T^k E)_i.
$$

## Depends on

- [Termination of finite-state roulette](finite-state-roulette-termination.md)
- [Law of completed paths from a start state](../../../../Probability/laws-of-large-numbers/roulette-path-law/path-pmf.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Unbiased estimator](../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/is-unbiased.md)

## Proof depends on

- [Unbiasedness of the visit-sum estimator of inverse matrix entries](visit-sum-estimator-of-inverse-matrix-entries.md)
- [A Russian-roulette step preserves the mean](roulette-step-preserves-mean.md)
- [Law of total expectation for a finite partition](../../../../Probability/moments/law-of-total-expectation-for-a-finite-partition/integral-eq-sum-measure-real-mul-integra.md)
- [Neumann series under a spectral radius below one](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md)

## Expansion

Check integrability for signed emissions by decomposing the score into the
visit sums for individual states. Verify the first-step equation, including
edges with $P_{xy}=0$, and identify its solution with the series.

## Sources

See the [roulette references](README.md#sources) for the conventions on
weights, visits, and emission. The signed mean result is derived here.
