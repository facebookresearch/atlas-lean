# Regression error bounds for plug-in classification

Let $(X,Y)$ have a probability law on $\mathcal X\times\{0,1\}$ for a measurable space $\mathcal X$. Let $\eta:\mathcal X\to[0,1]$ be a measurable version of $x\mapsto\mathbb P(Y=1\mid X=x)$. For any measurable estimate $\tilde\eta:\mathcal X\to[0,1]$, form the Bayes rule and the plug-in rule

$$
g^*(x)=\mathbf 1\{\eta(x)>1/2\},\qquad g(x)=\mathbf 1\{\tilde\eta(x)>1/2\}.
$$

Both rules predict $0$ at equality. Write $L(h)=\mathbb P(h(X)\ne Y)$ for the risk of a classifier $h$ and $L^*=L(g^*)$ for the Bayes risk. Then

$$
L(g)-L^*\le 2\,\mathbb E|\tilde\eta(X)-\eta(X)|
\le 2\sqrt{\mathbb E|\tilde\eta(X)-\eta(X)|^2}.
$$

The estimate is held fixed in these expectations over $X$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Kernel True Prob](../../pac-learning/bayes-optimal-predictor/kernel-true-prob.md)
- [Binary Bayes Classifier](../../pac-learning/1-nearest-neighbor-rule/binary-bayes-classifier.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Binary excess risk as weighted disagreement](binary-excess-risk-identity.md)
- [Disagreement at the binary classification threshold](binary-threshold-disagreement.md)
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Cauchy schwarz](../../../../Probability/moments/variances-and-covariances/covariance-of-random-variables/cauchy-schwarz.md)

## Sources

- W. Kotłowski and K. Dembczyński, [*Surrogate regret bounds for generalized classification performance metrics*](https://proceedings.mlr.press/v45/Kotlowski15.pdf), ACML 2015, Table 2, p. 306, and §4, pp. 309–311, (9)–(11) and the squared-error example (conditional comparison and averaging, with equal costs of $1/2$ rescaled to unit costs and labels interchanged).
- S. Hatko, [*k-Nearest Neighbour Classification of Datasets with a Family of Distances*](https://ruor.uottawa.ca/server/api/core/bitstreams/7ce0fcaf-7a8e-4ea8-969a-394c86856839/content), MSc thesis, University of Ottawa (2015), §2.2, equations (2.1)–(2.3) and Lemma 2.2.3 with proof, pp. 14–17 (both bounds for weighted estimates, with labels interchanged here).
- J.-Y. Audibert and A. B. Tsybakov, [*Fast learning rates for plug-in classifiers*](https://arxiv.org/pdf/0708.2321v1), Annals of Statistics 35 (2007), electronic reprint, §1, equations (1.1)–(1.3), pp. 1–3, and proof of Lemma 3.1, pp. 8–9 (the mean absolute error bound on $\mathbb R^d$ averaged over training samples and the pointwise comparison, with ties going to $1$).
- L. Devroye, L. Györfi and G. Lugosi, [*A Probabilistic Theory of Pattern Recognition*](https://doi.org/10.1007/978-1-4612-0711-5), Springer (1996), Chapters 2 and 6 (not read; unverified).
