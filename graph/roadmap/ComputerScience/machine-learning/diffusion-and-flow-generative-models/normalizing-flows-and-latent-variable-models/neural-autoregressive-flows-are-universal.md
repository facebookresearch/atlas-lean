# Neural autoregressive flows are universal density approximators

Neural autoregressive flows, whose triangular maps use strictly monotone neural networks in each coordinate, can transform a uniform random vector into any target with a strictly positive continuous density.

**Theorem (neural autoregressive flows are universal density approximators).** A deep sigmoidal flow on $\mathbb{R}$ is a map

$$
S(x; C) = \sigma^{-1}\Bigl( \sum_{j=1}^{n} w_j \, \sigma\Bigl( \frac{x - b_j}{\tau_j} \Bigr) \Bigr), \qquad w_j > 0, \ \sum_j w_j = 1, \ \tau_j > 0,
$$

with $\sigma$ the logistic function and parameters $C = (w_j, b_j, \tau_j)_{j \le n}$; it is strictly increasing in $x$. A neural autoregressive flow on $\mathbb{R}^m$ applies, in each coordinate $t$, such a map with parameters $C^t(x_{1:t-1})$ computed by a neural network from the previous coordinates, $G(x)_t = S(x_t; C^t(x_{1:t-1}))$. Let $Y$ be a random vector in $\mathbb{R}^m$ with a strictly positive continuous density and $X \sim \operatorname{Unif}((0, 1)^m)$. Then there is a sequence $(G_n)_{n \ge 1}$ of neural autoregressive flows with $G_n(X) \to Y$ in distribution. Consequently, neural autoregressive flows can approximate any such target law in the weak topology starting from a uniform (or, by a further monotone map, a Gaussian) base distribution.

## Expansion

Deep sigmoidal flows are dense, uniformly on compacts, in the strictly increasing continuous functions from $(0,1)$ onto $\mathbb{R}$, because convex combinations of shifted and scaled logistic functions approximate any continuous distribution function. Applying this to the conditional quantile functions of $Y$, which form the Knothe–Rosenblatt triangular map from the uniform law to $Y$, and approximating the dependence on previous coordinates by neural networks, gives the sequence $G_n$. Pages needed: the deep sigmoidal flow and its monotonicity, density of sigmoid mixtures among continuous distribution functions, the Knothe–Rosenblatt (inverse-Rosenblatt) construction, and the passage from uniform approximation of maps to convergence in distribution.

## Depends on

- [Density of a normalizing flow, forward form](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/densities-under-a-change-of-variables-normalizin/pdf-comp-apply-ae-eq.md)

## Proof depends on

- [Density of a normalizing flow, forward form](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/densities-under-a-change-of-variables-normalizin/pdf-comp-apply-ae-eq.md)

## Sources

- C.-W. Huang, D. Krueger, A. Lacoste and A. Courville, *Neural autoregressive flows*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 2078-2087, 2018; numbering of arXiv:1804.00779v1, Propositions 2 and 3. <https://arxiv.org/abs/1804.00779v1>
