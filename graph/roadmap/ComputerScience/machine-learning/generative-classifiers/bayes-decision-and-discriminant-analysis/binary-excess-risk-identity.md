# Binary excess risk as weighted disagreement

Let $X$ take values in a measurable space $\mathcal X$ and $Y$ in $\{0,1\}$. For their joint law, fix a measurable version $\eta:\mathcal X\to[0,1]$ of the conditional probability of $Y=1$ given $X$. The Bayes rule $g^*(x)=\mathbf 1\{\eta(x)>1/2\}$ predicts $0$ at a tie.

Write $L(h)=\mathbb P(h(X)\ne Y)$ for the error probability of a measurable classifier $h:\mathcal X\to\{0,1\}$. For every such $h$,

$$
L(h)-L(g^*)=2\,\mathbb E\!\left[\left|\eta(X)-\tfrac12\right|\,\mathbf 1\{h(X)\ne g^*(X)\}\right].
$$

Here $\mathbf 1$ denotes the indicator, and the expectation is over $X$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Kernel True Prob](../../pac-learning/bayes-optimal-predictor/kernel-true-prob.md)
- [Binary Bayes Classifier](../../pac-learning/1-nearest-neighbor-rule/binary-bayes-classifier.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)

## Proof depends on

- [The risk of the 0-1 loss is the 0-1 error](../../pac-learning/risk-of-the-0-1-loss/risk-zero-one-loss-eq-to-real-error.md)
- [Conditional error of a binary classifier](binary-conditional-error.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)

## Sources

- S. Boucheron, O. Bousquet and G. Lugosi, [*Theory of classification: a survey of some recent advances*](https://www.numdam.org/item/10.1051/ps:2005018.pdf), ESAIM: Probability and Statistics 9 (2005), §2, pp. 323–324, equation (1) (identity on a measurable feature space, with label $-1$ written as $0$).
- W. Kotłowski and K. Dembczyński, [*Surrogate regret bounds for generalized classification performance metrics*](https://proceedings.mlr.press/v45/Kotlowski15.pdf), ACML 2015, §4, pp. 309–310, conditional risk and regret around (9) and averaging after (11) (equal costs of $1/2$, rescaled to unit costs, with labels interchanged).
