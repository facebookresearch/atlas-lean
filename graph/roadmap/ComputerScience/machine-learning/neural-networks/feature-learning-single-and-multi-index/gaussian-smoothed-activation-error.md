# Gaussian-smoothed activation approximation error

Let $\sigma:\mathbb R\to\mathbb R$ be bounded and Borel measurable, let $\sigma^*:\mathbb R\to\mathbb R$ be Lipschitz, and let $U$ and $V$ be independent real Gaussian variables with mean zero and variance one. The Gaussian-smoothed activation approximation error is

$$
\tau^*(\sigma,\sigma^*)=\inf_{\kappa\in\mathbb R}\mathbb E_U\left[\left(\sigma^*(U)-\mathbb E_V[\sigma(\kappa U+V)]\right)^2\right].
$$

The inner expectation holds $U$ fixed and averages over $V$ alone. The definition does not require the infimum to be attained.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Ba, M. A. Erdogdu, T. Suzuki, Z. Wang, D. Wu, and G. Yang, "High-dimensional asymptotics of feature learning: how one gradient step improves the representation", Advances in Neural Information Processing Systems 35 (NeurIPS 2022), 37932–37946, doi:10.52202/068431-2749, Section 5, Equation (5.1).
