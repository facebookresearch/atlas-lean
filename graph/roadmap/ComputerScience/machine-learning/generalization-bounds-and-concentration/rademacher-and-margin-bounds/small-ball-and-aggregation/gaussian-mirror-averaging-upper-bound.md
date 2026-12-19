# Gaussian upper bound for model selection by mirror averaging

Let $X$ have law $P_X$ on a complete separable metric space with its Borel sets, and let $Y=f(X)+\xi$ be real, with regression function $f(X)=\mathbb E[Y\mid X]$. Given $X$, the error $\xi$ has a centred Gaussian law with variance at most $\sigma^2$, for a finite $\sigma^2>0$. Let $f_1,\ldots,f_M$ be fixed measurable real predictors, $M\ge 2$, such that for some finite $B>0$,

$$
\max_{1\le j\le M}\|f-f_j\|_{L^\infty(P_X)}\le B.
$$

For any integer $n\ge 1$, use the first $n-1$ of $n$ independent copies of $(X,Y)$ to form the mirror average $\widehat\theta_n$ with uniform initial weights and temperature $\beta\ge 2\sigma^2+2B^2$. For a probability vector $u$ use the loss $Q((x,y),u)=(y-\sum_{j=1}^M u_j f_j(x))^2$. Put $\widetilde f_n=\sum_{j=1}^M\widehat\theta_{n,j}f_j$.

Then, writing $\|h\|_2^2=\int h^2\,dP_X$,

$$
\mathbb E\|\widetilde f_n-f\|_2^2
\le \min_{1\le j\le M}\|f_j-f\|_2^2+\frac{\beta\log M}{n}.
$$

Here the expectation averages over the sample and $\log$ is natural. The uniform bound is on the differences, not on the individual functions.

## Depends on

- [Mirror averaging with uniform initial weights](uniform-mirror-averaging.md)
- [Weight vectors of the standard simplex](../../../../../Geometry/convex-geometry/convex-spaces/the-standard-simplex/mem-range-weights-iff.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Gaussian (normal) distribution on the real line](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

- [Oracle inequality for mirror averaging under a concave majorant](mirror-averaging-concave-majorant-bound.md)
- [Regression calibration is exact for a log-linear risk](../../../../../Probability/linear-models-multivariate/logistic-negative-log-likelihood-convexity-gradi/measurement-error-in-logistic-regression/integral-exp-affine-gaussian-real.md)
- The Hessian test for exponential concavity in Proposition 5.1 and the squared-loss calculation in §5.2, item 4.

## Sources

- A. Juditsky, P. Rigollet and A. B. Tsybakov, *Learning by mirror averaging*, Annals of Statistics 36 (2008), [electronic reprint, arXiv:math/0511468v4](https://arxiv.org/pdf/math/0511468v4), §3, (3.2)–(3.4), and §4, (4.2) (estimator); §5.1, (5.2), p. 12 (sampling and loss); §5.2, item 4, pp. 17–19, (5.8)–(5.9), Corollary 5.6 and the paragraph following it (conditional law, norms, temperature and conclusion).
