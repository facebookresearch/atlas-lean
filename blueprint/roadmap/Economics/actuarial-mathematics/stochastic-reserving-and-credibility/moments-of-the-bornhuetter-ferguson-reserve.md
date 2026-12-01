# Mean and variance of the reserve in the stochastic Bornhuetter–Ferguson model

In the [stochastic Bornhuetter–Ferguson model](stochastic-bornhuetter-ferguson-model.md), for every accident year $i$,

$$\mathbb E[U_i] = x_i, \qquad \mathbb E[R_i] = x_i\,(1 - z_{n+1-i}), \qquad \operatorname{Var}(R_i) = x_i\,\bigl(s^2_{n+2-i} + \dots + s^2_{n+1}\bigr).$$

So $x_i$ is the expected ultimate claims of accident year $i$, and the expected reserve has the form $\hat U_i(1 - \hat z_{n+1-i})$ of the Bornhuetter–Ferguson estimate, which does not depend on the observed amount $C_{i,n+1-i}$.

## Depends on

- [Stochastic Bornhuetter–Ferguson model](stochastic-bornhuetter-ferguson-model.md): the model.

## Proof depends on

- [Variance of a finite sum](../../../Probability/moments/variance-of-a-finite-sum/variance-sum.md): the variance of the reserve, a sum of independent increments, is the sum of their variances.

## Sources

- T. Mack, "The prediction error of Bornhuetter/Ferguson", *ASTIN Bulletin* 38(1):87–103, 2008, <https://doi.org/10.2143/AST.38.1.2030404>, Section 3, printed pp. 90–91.
