# Second-order impact of correlated shocks

Under the hypotheses of [second-order impact of microeconomic shocks](second-order-impact-of-microeconomic-shocks.md), let $i \ne j$ be two producers.

**Theorem.** At $A$,

$$\frac{\partial^2 \log Y}{\partial \log A_j\, \partial \log A_i} = \frac{\partial \lambda_i}{\partial \log A_j} = \frac{\lambda_i}{\xi} \sum_{k \ne j} \lambda_k \Bigl(1 - \frac{1}{\rho_{jk}}\Bigr) + \lambda_i\, \frac{\partial \log \xi}{\partial \log A_j} - \lambda_i \Bigl(1 - \frac{1}{\rho_{ji}}\Bigr).$$

**Proof.** The first equality is Hulten's identity $\lambda_i = \partial \log Y/\partial \log A_i$, differentiated in $\log A_j$.

As in the proof of the one-producer formula, for $k \ne j$ we have

$$\partial \log(\lambda_j/\lambda_k)/\partial \log A_j = 1 - 1/\rho_{jk},$$

and

$$\frac{\partial \log(\lambda_j/\xi)}{\partial \log A_j} = \sum_{k \ne j} \frac{\lambda_k}{\xi}\Bigl(1 - \frac{1}{\rho_{jk}}\Bigr).$$

Since $i \ne j$,

$$\partial \log(\lambda_i/\lambda_j)/\partial \log A_j = -(1 - 1/\rho_{ji}).$$

Writing

$$\log \lambda_i = \log \xi + \log(\lambda_j/\xi) + \log(\lambda_i/\lambda_j)$$

and differentiating in $\log A_j$,

$$\frac{\partial \log \lambda_i}{\partial \log A_j} = \frac{\partial \log \xi}{\partial \log A_j} + \sum_{k \ne j} \frac{\lambda_k}{\xi}\Bigl(1 - \frac{1}{\rho_{jk}}\Bigr) - \Bigl(1 - \frac{1}{\rho_{ji}}\Bigr).$$

Multiplying by $\lambda_i$ gives the formula. ∎

## Depends on

- [Second-order impact of microeconomic shocks](second-order-impact-of-microeconomic-shocks.md)

## Proof depends on

- [Hulten's theorem](hulten-s-theorem.md)

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 2, Proposition 3 (correlated shocks). Locators are to NBER Working Paper 23145, revised September 2018, p. 11.
