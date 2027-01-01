# Cover-Hart bounds on the asymptotic nearest neighbor risk

Let $(X,Y)$ be a test pair from a mixture of $M\ge 2$ classes on a separable metric space, with feature law $\mu$. Let $R_n$ be the probability of misclassifying $Y$ by the label of the nearest neighbor of $X$ among $n\ge 1$ independent training copies, independent of the test pair. Use the least index to break distance ties. Take the common reference measure $\nu$ to be σ-finite for two classes and a probability measure for more than two. For $\mu$-almost every feature $x$, assume that $\mu(\{x\})>0$ or that each class density $f_j$ is continuous at $x$.

The limit $R$ of $R_n$ exists. In terms of the posterior class probabilities $p_j(X)$ and the Bayes risk $R^*$ for 0-1 loss,

$$
R=\mathbb E\left[1-\sum_{j=1}^M p_j(X)^2\right],
\qquad
R^*\le R\le R^*\left(2-\frac{M}{M-1}R^*\right)\le 2R^*.
$$

For $M=2$ the sharp upper bound is $2R^*(1-R^*)$. For each $M$ and each prescribed Bayes risk in $[0,1-1/M]$, some distribution under these hypotheses attains the lower bound $R^*$ and some distribution attains the quadratic upper bound.

## Depends on

- [Nearest neighbor risk for a mixture of classes](classification-risk.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Probability density function of a random variable](../../../../../Probability/distributions/distribution-functions/probability-density-functions/pdf.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Nearest Neighbor Index](../../../pac-learning/1-nearest-neighbor-rule/nearest-neighbor-index.md)
- [One Nearest Neighbor](../../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)
- [The 0-1 loss](../../../supervised-learning/bayes-classifier/zero-one-loss.md)
- [The Bayes risk for the 0-1 loss](../../../supervised-learning/bayes-classifier/bayes-risk-zero-one-loss.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Limit of the conditional nearest neighbor error](conditional-error-limit.md)
- [Cover-Hart pointwise bound for posterior probabilities](posterior-error-bound.md)
- [The Bayes classifier is optimal](../../../supervised-learning/bayes-classifier/is-bayes-estimator.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Jensen's inequality](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Sources

- T. M. Cover and P. E. Hart, [*Nearest Neighbor Pattern Classification*](https://isl.stanford.edu/~cover/papers/transIT/0021cove.pdf), IEEE Transactions on Information Theory 13(1) (1967), 21–27, abstract, p. 21, for the factor two; §IV, (6)–(7), p. 23, for optimality; §VI, theorems (13) and (29), pp. 24–25, with (22)–(26), (28), (30)–(36) and (38) for the limit and inequalities, and p. 26 through (39) for sharpness.
- Further reference: L. Devroye, L. Györfi and G. Lugosi, [*A Probabilistic Theory of Pattern Recognition*](https://doi.org/10.1007/978-1-4612-0711-5), Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 5 (not read; unverified).
