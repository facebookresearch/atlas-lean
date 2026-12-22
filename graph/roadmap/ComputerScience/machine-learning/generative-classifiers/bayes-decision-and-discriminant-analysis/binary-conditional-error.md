# Conditional error of a binary classifier

Let $(X,Y)$ have a probability law on $\mathcal X\times\{0,1\}$, where $\mathcal X$ is a measurable space. Choose a measurable version $\eta(x)=\mathbb P(Y=1\mid X=x)$ with values in $[0,1]$.

For any measurable classifier $h:\mathcal X\to\{0,1\}$, the conditional probability of a mistake given $X=x$ satisfies

$$
\mathbb P(h(X)\ne Y\mid X=x)=\eta(x)+(1-2\eta(x))h(x)
$$

for almost every $x$ under the law of $X$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Kernel True Prob](../../pac-learning/bayes-optimal-predictor/kernel-true-prob.md)
- [The 0-1 loss as an abstract loss](../../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)

## Proof depends on

- [Taking out what is known](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)

## Sources

- W. Kotłowski and K. Dembczyński, [*Surrogate regret bounds for generalized classification performance metrics*](https://proceedings.mlr.press/v45/Kotlowski15.pdf), ACML 2015, §4, pp. 309–310, conditional risk just before (9) (equal costs of $1/2$ rescaled to unit costs, with $-1$ written as $0$).
- S. Hatko, [*k-Nearest Neighbour Classification of Datasets with a Family of Distances*](https://ruor.uottawa.ca/server/api/core/bitstreams/7ce0fcaf-7a8e-4ea8-969a-394c86856839/content), MSc thesis, University of Ottawa (2015), §1.2.1, pp. 6–7, proof of Theorem 1.2.1 (the two conditional error probabilities, written here as one formula).
