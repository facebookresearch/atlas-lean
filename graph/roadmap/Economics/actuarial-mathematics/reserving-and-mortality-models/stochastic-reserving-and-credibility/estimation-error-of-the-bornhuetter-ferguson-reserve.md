# Estimation error of the Bornhuetter–Ferguson reserve

In the [stochastic Bornhuetter–Ferguson model](stochastic-bornhuetter-ferguson-model.md), fix an accident year $i$ and let $\hat U$ and $\hat z$ be square-integrable estimators of $x_i$ and of $z_{n+1-i}$ that are independent of each other, with $\mathbb E[\hat U] = x_i$ and $\mathbb E[\hat z] = z_{n+1-i}$. Then the Bornhuetter–Ferguson reserve estimate $\hat R = \hat U (1 - \hat z)$ satisfies

$$\mathbb E[\hat R] = \mathbb E[R_i], \qquad \operatorname{Var}(\hat R) = \bigl(x_i^2 + \operatorname{Var}(\hat U)\bigr)\operatorname{Var}(\hat z) + \operatorname{Var}(\hat U)\,\bigl(1 - z_{n+1-i}\bigr)^2.$$

## Depends on

- [Stochastic Bornhuetter–Ferguson model](stochastic-bornhuetter-ferguson-model.md): $x_i$, $z_k$ and $R_i$.

## Proof depends on

- [Mean and variance of the reserve in the stochastic Bornhuetter–Ferguson model](moments-of-the-bornhuetter-ferguson-reserve.md): $\mathbb E[R_i] = x_i(1 - z_{n+1-i})$.
- [Expectation of a product of independent functions factors](../../../../Probability/laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md): with $z = z_{n+1-i}$, $\mathbb E[\hat R] = \mathbb E[\hat U]\,\mathbb E[1 - \hat z]$ $= x_i(1 - z)$, and $\mathbb E[\hat R^2]$ factors as displayed after this list. Subtracting $\mathbb E[\hat R]^2 = x_i^2(1 - z)^2$ gives the variance.

$$\mathbb E[\hat R^2] = \mathbb E[\hat U^2]\,\mathbb E[(1 - \hat z)^2] = \bigl(x_i^2 + \operatorname{Var}(\hat U)\bigr) \bigl(\operatorname{Var}(\hat z) + (1 - z)^2\bigr).$$

## Sources

- T. Mack, "The prediction error of Bornhuetter/Ferguson", *ASTIN Bulletin* 38(1):87–103, 2008, <https://doi.org/10.2143/AST.38.1.2030404>, Section 4 (the reserve estimate $\hat U_i(1 - z^*_{n+1-i})$ and its unbiasedness under properties (b), (d), (e)) and Section 5 (the formula for $\operatorname{Var}(R_i^{BF})$ from the variance of a product of independent random variables).
