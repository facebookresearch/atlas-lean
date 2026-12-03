# Moments of the second-order approximation under normal shocks

Let $Y : \mathbb{R}^N \to \mathbb{R}$ be twice differentiable at $\mu \in \mathbb{R}^N$, with gradient entries $Y_i$ and Hessian entries $Y_{ij}$ at $\mu$. Let $A$ be a random vector with independent normal components $A_i \sim N(\mu_i, \sigma_i^2)$. Let

$$Y^*(A) = Y(\mu) + \sum_i Y_i (A_i - \mu_i) + \frac12 \sum_{i,j} Y_{ij} (A_i - \mu_i)(A_j - \mu_j)$$

be the second-order Taylor approximation of $Y$ at $\mu$.

**Theorem.**

$$E\,Y^*(A) = Y(\mu) + \frac12 \sum_i Y_{ii}\, \sigma_i^2, \qquad \operatorname{Var} Y^*(A) = \sum_i Y_i^2 \sigma_i^2 + \frac12 \sum_{i,j} Y_{ij}^2\, \sigma_i^2 \sigma_j^2.$$

## Depends on

None.

## Proof depends on

None.

## Proof sketch

A proof writes $X_i = A_i - \mu_i$, which are independent and centered normal, and needs three facts: $E X_i^3 = 0$, $E X_i^4 = 3\sigma_i^4$, and the factorization of expectations of products of independent variables. Those facts need linked provider pages, which this page does not yet name.

- The mean follows from $E X_i X_j = \sigma_i^2 \mathbf 1(i = j)$.
- In the variance, the cross term between the linear and quadratic parts vanishes, because every term has an odd moment.
- The variance of the quadratic part is $\frac14 \operatorname{Var}\bigl(\sum_{i,j} Y_{ij} X_i X_j\bigr)$. Expanding it, with the symmetry $Y_{ij} = Y_{ji}$, gives $\frac14 \cdot 2 \sum_{i,j} Y_{ij}^2 \sigma_i^2 \sigma_j^2$: the diagonal terms use $\operatorname{Var}(X_i^2) = 2\sigma_i^4$.

The source also computes the third central moment and skewness of $Y^*$. That formula is not stated here.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Appendix D (macro moment approximations), mean and variance of the second-order approximation. Locators are to NBER Working Paper 23145, revised September 2018, pp. 69–71.
