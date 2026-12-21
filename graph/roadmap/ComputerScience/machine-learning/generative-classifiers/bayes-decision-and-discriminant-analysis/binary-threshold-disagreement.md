# Disagreement at the binary classification threshold

For $p,q\in[0,1]$, let $b(t)$ be $1$ if $t>1/2$ and $0$ otherwise. If $b(p)\ne b(q)$, then

$$
\left|p-\tfrac12\right|\le |p-q|.
$$

## Depends on

- [Binary Bayes Classifier](../../pac-learning/1-nearest-neighbor-rule/binary-bayes-classifier.md)

## Proof depends on

None.

## Sources

- J.-Y. Audibert and A. B. Tsybakov, [*Fast learning rates for plug-in classifiers*](https://arxiv.org/pdf/0708.2321v1), Annals of Statistics 35 (2007), electronic reprint, proof of Lemma 3.1, pp. 8–9 (pointwise implication, with labels interchanged here so that ties go to $0$).
- W. Kotłowski and K. Dembczyński, [*Surrogate regret bounds for generalized classification performance metrics*](https://proceedings.mlr.press/v45/Kotlowski15.pdf), ACML 2015, §4, p. 310, proof of (10) (threshold $1/2$, with labels interchanged).
