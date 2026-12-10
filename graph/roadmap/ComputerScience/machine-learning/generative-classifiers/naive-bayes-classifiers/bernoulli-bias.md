# Bias of the Bernoulli naive Bayes log-odds

For a naive Bayes model with two classes and
Boolean features, the Bernoulli bias is

$$\log \frac{P(\text{true})}{P(\text{false})} +
\sum_i \log \frac{P(x_i = 0 \mid \text{true})}{P(x_i = 0 \mid \text{false})}.$$

Division and logarithm are Lean's total ones ($a/0 = 0$, $\log 0 = 0$). For the identity the bias
enters when all prior and conditional probabilities are strictly positive, see [Log joint odds of
Bernoulli naive Bayes are affine](log-joint-sub.md).
