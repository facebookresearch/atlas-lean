# Plug-in classifier excess risk bound

The excess misclassification risk of any plug-in classifier is at most twice the $L^1$ distance between the estimated and true regression functions.

**Theorem (plug-in excess risk).** Let $(X,Y)$ take values in $\mathcal X\times\{0,1\}$ for a measurable space $\mathcal X$, let $\eta(x)=\mathbb P(Y=1\mid X=x)$ and let $g^*(x)=\mathbf 1\{\eta(x)>1/2\}$ be the Bayes classifier with risk $L^*=\mathbb P(g^*(X)\ne Y)$. For any measurable $\tilde\eta:\mathcal X\to[0,1]$ let $g(x)=\mathbf 1\{\tilde\eta(x)>1/2\}$ (ties $\tilde\eta(x)=1/2$ go to label $0$). Then

$$
L(g)-L^*=2\,\mathbb E\big[|\eta(X)-\tfrac12|\,\mathbf 1\{g(X)\ne g^*(X)\}\big]\le 2\,\mathbb E|\eta(X)-\tilde\eta(X)|\le 2\big(\mathbb E|\eta(X)-\tilde\eta(X)|^2\big)^{1/2},
$$

where $L(g)=\mathbb P(g(X)\ne Y)$.

## Expansion

Define the conditional risk $\mathbb P(g(X)\ne Y\mid X=x)=\eta(x)+(1-2\eta(x))g(x)$ and derive the excess-risk identity by subtracting the Bayes conditional risk. Show pointwise that $g(x)\ne g^*(x)$ forces $\eta(x)$ and $\tilde\eta(x)$ to lie on opposite sides of $1/2$ (or at $1/2$), so $|\eta(x)-1/2|\le|\eta(x)-\tilde\eta(x)|$. Integrate and finish with the Cauchy–Schwarz inequality.

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Sources

- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 2 (the Bayes error and plug-in decisions) and Chapter 6. <https://doi.org/10.1007/978-1-4612-0711-5>
