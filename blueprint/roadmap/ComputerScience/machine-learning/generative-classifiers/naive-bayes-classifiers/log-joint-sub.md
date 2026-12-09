# Log joint odds of Bernoulli naive Bayes are affine

For a naive Bayes model with two classes
and finitely many Boolean features, with strictly positive prior and conditional probabilities,
$\log J(\text{true}, x) - \log J(\text{false}, x) = b + \sum_i w_i \mathbf{1}\{x_i = \text{true}\}$
for every feature vector $x$, where $J$ is the joint probability, $b$ the [bias](bernoulli-bias.md)
and $w_i$ the [weights](bernoulli-weight.md).
