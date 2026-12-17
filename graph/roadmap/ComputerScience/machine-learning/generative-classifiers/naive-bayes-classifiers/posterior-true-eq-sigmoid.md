# Logistic form of the naive Bayes posterior

For a naive Bayes
model with two classes and finitely many Boolean features, with strictly positive prior and
conditional probabilities, the posterior probability of the class $\text{true}$ given a feature
vector $x$ is $\sigma\bigl(b + \sum_i w_i \mathbf{1}\{x_i = \text{true}\}\bigr)$, where
$\sigma(z) = 1/(1 + e^{-z})$ is the logistic function, $b$ the [bias](bernoulli-bias.md) and $w_i$
the [weights](bernoulli-weight.md).
