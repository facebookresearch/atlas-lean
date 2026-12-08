# Wang transform

Let $\Phi$ be the standard normal distribution function. For a random variable with distribution function $F$ and a parameter $\lambda \in \mathbb R$, the market price of risk, the Wang transform is the distribution function

$$F^*(x) = \Phi\bigl(\Phi^{-1}(F(x)) + \lambda\bigr),$$

with the conventions $\Phi^{-1}(0) = -\infty$, $\Phi^{-1}(1) = +\infty$, $\Phi(-\infty) = 0$ and $\Phi(+\infty) = 1$, so that $F^*(x) = 0$ where $F(x) = 0$ and $F^*(x) = 1$ where $F(x) = 1$; and, for a discount factor $D$ (the time-zero price of a unit payable at horizon $T$), the risk-adjusted value of an asset with distribution $F$ at horizon $T$ is $D$ times the mean under $F^*$, when that mean is finite. For a liability with loss variable $X$ and survival function $S(x) = 1 - F(x)$ the transform is applied in the form $S^*(x) = \Phi\bigl(\Phi^{-1}(S(x)) + \lambda\bigr)$.

## Expansion

Statement prerequisites:

- [Standard normal CDF](../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md): the transform is defined through the standard normal distribution function and its inverse.

Proof prerequisites:

This page gives a definition; there is no proof.

## Sources

- S. S. Wang, "A universal framework for pricing financial and insurance risks", *ASTIN Bulletin* 32(2):213–234, 2002, <https://doi.org/10.2143/AST.32.2.1027>, equations (1)–(2). On printed p. 216 the author attributes the transform to his earlier paper, S. S. Wang, *Journal of Risk and Insurance* 67(1):15–36, 2000.
