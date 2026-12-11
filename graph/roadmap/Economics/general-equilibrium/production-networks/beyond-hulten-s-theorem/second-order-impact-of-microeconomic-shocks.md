# Second-order impact of microeconomic shocks

In an [efficient production economy with Hicks-neutral productivity](efficient-production-economy-with-hicks-neutral-productivity.md), suppose that on a neighborhood of a point $A$:

- equilibrium output $Y$ is twice continuously differentiable with positive partial derivatives;
- every sales share is positive, and [Hulten's theorem](hulten-s-theorem.md) holds at every point: $\lambda_j = \partial \log Y/\partial \log A_j$.

Use the [GE elasticities of substitution and the input-output multiplier](ge-elasticities-of-substitution-and-the-input-output-multiplier.md) of $Y$.

**Theorem.** At $A$, for every producer $i$,

$$\frac{\partial^2 \log Y}{\partial (\log A_i)^2} = \frac{\partial \lambda_i}{\partial \log A_i} = \frac{\lambda_i}{\xi} \sum_{j \ne i} \lambda_j \Bigl(1 - \frac{1}{\rho_{ij}}\Bigr) + \lambda_i\, \frac{\partial \log \xi}{\partial \log A_i}.$$

**Proof.** The first equality is Hulten's identity $\lambda_i = \partial \log Y/\partial \log A_i$, differentiated in $\log A_i$.

For the second, write $Y_j = \partial Y/\partial A_j$, so that $\lambda_j = A_j Y_j/Y$. For $j \ne i$, $A_j$ does not depend on $A_i$, so

$$\frac{\partial \log(\lambda_i/\lambda_j)}{\partial \log A_i} = 1 + \frac{\partial \log(Y_i/Y_j)}{\partial \log A_i} = 1 - \frac{1}{\rho_{ij}}.$$

Since $\xi = \sum_j \lambda_j$,

$$\frac{\lambda_i}{\xi} = \Bigl(1 + \sum_{j \ne i} \frac{\lambda_j}{\lambda_i}\Bigr)^{-1}.$$

Differentiating its logarithm in $\log A_i$,

$$\frac{\partial \log(\lambda_i/\xi)}{\partial \log A_i} = -\frac{\lambda_i}{\xi} \sum_{j \ne i} \frac{\lambda_j}{\lambda_i}\, \frac{\partial \log(\lambda_j/\lambda_i)}{\partial \log A_i} = \sum_{j \ne i} \frac{\lambda_j}{\xi}\Bigl(1 - \frac{1}{\rho_{ij}}\Bigr).$$

Hence

$$\frac{\partial \lambda_i}{\partial \log A_i} = \lambda_i\Bigl(\frac{\partial \log \xi}{\partial \log A_i} + \frac{\partial \log(\lambda_i/\xi)}{\partial \log A_i}\Bigr) = \lambda_i \frac{\partial \log \xi}{\partial \log A_i} + \frac{\lambda_i}{\xi}\sum_{j \ne i} \lambda_j\Bigl(1 - \frac{1}{\rho_{ij}}\Bigr). \qquad \blacksquare$$

The formula holds at the steady state $A = (1, \dots, 1)$, where the source states it.

## Depends on

- [Efficient production economy with Hicks-neutral productivity](efficient-production-economy-with-hicks-neutral-productivity.md)
- [GE elasticities of substitution and the input-output multiplier](ge-elasticities-of-substitution-and-the-input-output-multiplier.md)

## Proof depends on

- [Hulten's theorem](hulten-s-theorem.md)

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 2, equation (2) and Theorem 2. Locators are to NBER Working Paper 23145, revised September 2018, pp. 9–10.
