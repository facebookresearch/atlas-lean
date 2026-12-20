# Mean and variance of the reserve in the stochastic Bornhuetter–Ferguson model

In the [stochastic Bornhuetter–Ferguson model](stochastic-bornhuetter-ferguson-model.md), for every accident year $i$,

$$\mathbb E[U_i] = x_i, \qquad \mathbb E[R_i] = x_i\,(1 - z_{n+1-i}), \qquad \operatorname{Var}(R_i) = x_i\,\bigl(s^2_{n+2-i} + \dots + s^2_{n+1}\bigr).$$

So $x_i$ is the expected ultimate claims of accident year $i$, and the expected reserve has the form $\hat U_i(1 - \hat z_{n+1-i})$ of the Bornhuetter–Ferguson estimate, which does not depend on the observed amount $C_{i,n+1-i}$.

## Depends on

- [Stochastic Bornhuetter–Ferguson model](stochastic-bornhuetter-ferguson-model.md): the model.

## Proof depends on

- [Variance of a finite sum](../../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md): $R_i = S_{i,n+2-i} + \dots + S_{i,n+1}$, each $S_{i,k}$ is square-integrable because (BF3) gives it a finite variance, so $\operatorname{Var}(R_i)$ is the sum of the covariances $\operatorname{cov}(S_{i,k}, S_{i,l})$.
- [Expectation of a product of independent functions factors](../../../../Probability/laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md): taken with both functions the identity, for $k \ne l$ the increments $S_{i,k}$ and $S_{i,l}$ are independent by (BF1), and $S_{i,k} S_{i,l}$ is integrable since both are square-integrable, so $\operatorname{cov}(S_{i,k}, S_{i,l})$ $= \mathbb E[S_{i,k} S_{i,l}] - \mathbb E[S_{i,k}]\,\mathbb E[S_{i,l}]$ $= 0$; hence $\operatorname{Var}(R_i) = \sum_k \operatorname{Var}(S_{i,k})$ $= x_i \sum_k s_k^2$.

## Sources

- T. Mack, "The prediction error of Bornhuetter/Ferguson", *ASTIN Bulletin* 38(1):87–103, 2008, <https://doi.org/10.2143/AST.38.1.2030404>, Section 3, printed pp. 90–91.
