# Nearest neighbor risk for a mixture of classes

On a separable metric space $(S,d)$ with its Borel σ-algebra, fix $M\ge 2$ classes with prior probabilities $\pi_1,\ldots,\pi_M\ge 0$ summing to one. Each class $j$ has a nonnegative measurable density $f_j$ of integral one against a common σ-finite measure $\nu$. Draw a feature $X$ and label $Y\in\{1,\ldots,M\}$ with joint law

$$
\Pr(X\in A,Y=j)=\pi_j\int_A f_j\,d\nu
\quad (A\text{ Borel},\ 1\le j\le M).
$$

Write $\mu$ for the law of $X$, $f=\sum_j\pi_j f_j$ for its density and $p_j(x)=\pi_j f_j(x)/f(x)$ for the posterior probability of class $j$ where $0<f(x)<\infty$. Posterior expressions are taken $\mu$-almost everywhere. Write $b(x)=1-\max_j p_j(x)$ for the conditional Bayes error and $R^*=\mathbb E[b(X)]$ for the Bayes risk under 0-1 loss.

Let $(X_i,Y_i)_{i\ge 1}$ be independent copies of $(X,Y)$, independent also of the test pair $(X,Y)$. For $n\ge 1$, let $I_n$ be the least index minimizing $d(X,X_i)$ over $1\le i\le n$, and put $Z_n=X_{I_n}$. The nearest neighbor risk is

$$
R_n=\Pr(Y_{I_n}\ne Y),
$$

where the probability includes both the training sample and the test pair. The asymptotic risk is $R=\lim_{n\to\infty}R_n$ when this limit exists.

## Depends on

- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Probability vectors](../../../bayesian-inference-and-sampling/conjugate-priors/prob-vectors.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability density function of a random variable](../../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [The 0-1 loss](../../../supervised-learning/bayes-classifier/zero-one-loss.md)
- [The Bayes risk for the 0-1 loss](../../../supervised-learning/bayes-classifier/bayes-risk-zero-one-loss.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Nearest Neighbor Index](../../../pac-learning/1-nearest-neighbor-rule/nearest-neighbor-index.md)
- [One Nearest Neighbor](../../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)

## Proof depends on

None.

## Sources

- T. M. Cover and P. E. Hart, [*Nearest Neighbor Pattern Classification*](https://isl.stanford.edu/~cover/papers/transIT/0021cove.pdf), IEEE Transactions on Information Theory 13(1) (1967), 21–27, §II, (1), p. 22, for classification; §IV, (4)–(8), p. 23, and §VI, (10)–(12), (20) and (32), pp. 24–25, for the distribution, posteriors and risks.
- T. R. Cesari and R. Colomboni, [*A Nearest Neighbor Characterization of Lebesgue Points in Metric Measure Spaces*](https://arxiv.org/pdf/2007.03937v4), arXiv:2007.03937v4 (2021), §2.4, (16), pp. 19–20, for the least-index convention. Journal edition: [*Mathematical Statistics and Learning* 3(1) (2020), 71–112](https://doi.org/10.4171/msl/19) (not read; unverified).
