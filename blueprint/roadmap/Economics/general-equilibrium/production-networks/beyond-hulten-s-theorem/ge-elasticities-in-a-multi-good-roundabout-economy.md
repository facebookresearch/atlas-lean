# GE elasticities in a multi-good roundabout economy

An economy has $N$ goods and one factor in fixed supply $L$. For each good $i$, fix $\omega_{il} \in (0, 1)$ and $\theta_i > 0$ with $\theta_i \ne 1$, and let $\rho_i = (\theta_i - 1)/\theta_i$.

- Good $i$ is produced from labor $l_i$ and from itself, $x_i$:

    $$\frac{y_i}{\bar y_i} = A_i\Bigl(\omega_{il}\Bigl(\frac{l_i}{\bar l_i}\Bigr)^{\rho_i} + (1 - \omega_{il})\Bigl(\frac{x_i}{\bar x_i}\Bigr)^{\rho_i}\Bigr)^{1/\rho_i}.$$

    The steady-state constants are $\bar l_i = L/N$ and $\bar x_i = (1 - \omega_{il})\bar y_i$.

- Consumption is $c_i = y_i - x_i$, and aggregate output is $Y = \prod_i c_i^{1/N}$.
- Labor is freely reallocated: $\sum_i l_i = L$.

Let $Y(A)$ be the maximum of $Y$ over all allocations, and use the [GE elasticities of substitution and the input-output multiplier](ge-elasticities-of-substitution-and-the-input-output-multiplier.md) of this function.

**Theorem.** For each $i$, let $J_i \ni 1$ be the open interval of the [roundabout economy](variable-input-output-multiplier-in-a-roundabout-economy.md) with parameters $\omega_{il}, \theta_i$, and let $\xi_i(A_i)$ be its input-output multiplier. For $A \in \prod_i J_i$:

1. the efficient allocation has $l_i = L/N$ for every $i$, and $\partial \log Y/\partial \log A_i = \xi_i(A_i)/N$;
2. $1 - \dfrac{1}{\rho_{ij}} = (\xi_i - 1)(\theta_i - 1)$ for every $j \ne i$, which at $A = (1, \dots, 1)$ is $(\theta_i - 1)\bigl(\frac{1}{\omega_{il}} - 1\bigr)$;
3. $\xi = \frac1N \sum_k \xi_k$, and

    $$\dfrac{\partial \log \xi}{\partial \log A_i} = \dfrac{\xi_i(\xi_i - 1)(\theta_i - 1)}{N\xi}.$$

**Proof.**

- *Separation.* The production function is homogeneous of degree one in $(l_i, x_i)$. So the maximal net output from labor $l_i$, $c_i^*(A_i, l_i) = \max_{x_i} (y_i - x_i)$, satisfies $c_i^*(A_i, l_i) = (l_i/\bar l_i)\, c_i^*(A_i, \bar l_i)$: scale $x_i$ with $l_i$. Hence

    $$\log Y = \frac{1}{N}\sum_i \Bigl(\log \frac{l_i}{\bar l_i} + \log c_i^*(A_i, \bar l_i)\Bigr).$$

    Maximizing the strictly concave $\sum_i \log l_i$ subject to $\sum_i l_i = L$ gives $l_i = L/N = \bar l_i$, whatever $A$ is.

- *Each sector is a roundabout economy.* With $l_i = \bar l_i$, $c_i^*(A_i, \bar l_i)$ is the efficient net output of the roundabout economy with parameters $\omega_{il}, \theta_i$. So $\log Y = \frac1N \sum_i \log c_i^*(A_i, \bar l_i)$, and $\partial \log Y/\partial \log A_i = \xi_i(A_i)/N$.
- *Part 2.* With $Y_i = \partial Y/\partial A_i = Y \xi_i/(N A_i)$,

    $$\log\frac{Y_i}{Y_j} = \log \xi_i(A_i) - \log \xi_j(A_j) - \log A_i + \log A_j.$$

    By the roundabout economy, $\partial \log \xi_i/\partial \log A_i = (\xi_i - 1)(\theta_i - 1)$, so $1/\rho_{ij} = 1 - (\xi_i - 1)(\theta_i - 1)$. At $A = (1, \dots, 1)$, $\xi_i = 1/\omega_{il}$.

- *Part 3.* $\xi = \sum_k \partial \log Y/\partial \log A_k = \frac1N \sum_k \xi_k$. Only $\xi_i$ depends on $A_i$, so

    $$\frac{\partial \log \xi}{\partial \log A_i} = \frac{1}{N\xi}\,\frac{\partial \xi_i}{\partial \log A_i} = \frac{\xi_i(\xi_i - 1)(\theta_i - 1)}{N\xi}. \qquad \blacksquare$$

## Depends on

- [GE elasticities of substitution and the input-output multiplier](ge-elasticities-of-substitution-and-the-input-output-multiplier.md)

## Proof depends on

- [Variable input-output multiplier in a roundabout economy](variable-input-output-multiplier-in-a-roundabout-economy.md)

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Appendix B (generalization of Section 3.2 to multiple goods) and Proposition 11. Locators are to NBER Working Paper 23145, revised September 2018, pp. 61–62.
