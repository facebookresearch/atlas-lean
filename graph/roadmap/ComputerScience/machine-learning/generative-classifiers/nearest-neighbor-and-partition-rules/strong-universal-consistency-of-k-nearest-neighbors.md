# Strong universal consistency of the k-nearest-neighbor rule

If $k\to\infty$ and $k/n\to0$, the k-nearest neighbor rule in $\mathbb R^d$ is strongly universally consistent, with an exponential bound on the deviation of its risk once $n$ is large for the given distribution.

**Theorem (strong universal consistency of k-NN).** Let $(X,Y)\in\mathbb R^d\times\{0,1\}$ have any distribution for which ties among the distances $\|X-X_i\|$ occur with probability zero, and let $g_n$ be the $k$-nearest neighbor majority vote rule built from $n$ i.i.d. samples, with $L_n=\mathbb P(g_n(X)\ne Y\mid\mathcal D_n)$ its conditional risk. If $k=k_n\to\infty$ and $k_n/n\to0$, then for every $\varepsilon>0$ there is $n_0$, depending on $\varepsilon$, on the distribution and on the sequence $(k_n)$, such that for $n\ge n_0$,

$$
\mathbb P(L_n-L^*>\varepsilon)\le2\exp\!\Big(-\frac{n\varepsilon^2}{72\,\gamma_d^2}\Big),
$$

where $\gamma_d$ is the minimal number of cones of angle $\pi/6$ centered at the origin that cover $\mathbb R^d$. The constant in the exponent is distribution-free; the starting time $n_0$ is not. Consequently $L_n\to L^*$ almost surely for every such distribution.

## Expansion

Stone's cone-covering lemma: in a finite set of $m$ points in $\mathbb R^d$ with no distance ties at any point, each point is among the $k$ nearest neighbors of at most $k\gamma_d$ other points, for $1\le k<m$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution on possibly different measure spaces](../../../../Probability/foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Kernel True Prob](../../pac-learning/bayes-optimal-predictor/kernel-true-prob.md)
- [Binary Bayes Classifier](../../pac-learning/1-nearest-neighbor-rule/binary-bayes-classifier.md)
- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Stone's theorem on universal consistency of local averaging rules](stone-universal-consistency-theorem.md)
- [Regression error bounds for plug-in classification](../bayes-decision-and-discriminant-analysis/plug-in-regression-error-bounds.md)
- [Measurability of the conditional true-label probability](../../pac-learning/bayes-optimal-predictor/measurable-kernel-true-prob.md)
- [Cauchy–Schwarz inequality](../../../../Probability/moments/variances-and-covariances/covariance-of-random-variables/cauchy-schwarz.md)
- [Marked items in a uniform random sample](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)
- [Variance of the hypergeometric distribution](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/sum-sq-sub-mean-mul-hypergeometric-real.md)
- [McDiarmid's inequality, upper tail](../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-sub-integral-ge-le-of-bound.md)
- [McDiarmid's inequality, lower tail](../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-integral-sub-ge-le-of-bound.md)
- [Convergence of the geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Sources

- L. Devroye, L. Györfi, A. Krzyżak and G. Lugosi, *On the strong universal consistency of nearest neighbor regression function estimates*, Annals of Statistics 22(3) (1994), main theorem. <https://doi.org/10.1214/aos/1176325633>
- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 11. <https://doi.org/10.1007/978-1-4612-0711-5>
