# The Bernoulli mean is the logistic function

Take $X = \{\text{false}, \text{true}\}$, base
weights $h \equiv 1$, the one-dimensional sufficient statistic $T(b) = 1$ if $b$ is true and
$T(b) = 0$ otherwise, and a natural parameter $\eta \in \mathbb{R}$, with log-partition function
$A(\eta) = \log \sum_{b} e^{\eta T(b)}$ and density $p_\eta(b) = e^{\eta T(b) - A(\eta)}$. Then the
mean of the sufficient statistic is the logistic function:

$$\sum_{b} p_\eta(b)\, T(b) = \sigma(\eta), \qquad \sigma(\eta) = \frac{1}{1 + e^{-\eta}}.$$
