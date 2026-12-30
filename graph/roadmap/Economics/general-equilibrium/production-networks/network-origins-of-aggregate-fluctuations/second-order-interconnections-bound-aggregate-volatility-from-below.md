# Second-order interconnections bound aggregate volatility from below

Consider a sequence of [Cobb–Douglas input–output economies](cobb-douglas-input-output-economy.md) $\mathcal E_n$ with input–output matrices $W_n$ and coefficients of variation $CV_n$ of their degrees. Their log sectoral shocks are independent across sectors, with mean zero and variances in a fixed interval $(\underline\sigma^2, \bar\sigma^2)$ with $\underline\sigma > 0$. Let $y_n = v_n^{\top}\varepsilon_n$ be aggregate output, with $v_n$ the influence vector.

**Theorem.**

$$(\operatorname{var} y_n)^{1/2} = \Omega\Bigl(\frac{1}{\sqrt n} + \frac{CV_n}{\sqrt n} + \frac{\sqrt{\tau_2(W_n)}}{n}\Bigr),$$

where $\tau_2$ is the [second-order interconnectivity coefficient](second-order-interconnectivity-coefficient.md).

## Depends on

- [Aggregate output is an influence-weighted sum of sectoral shocks](aggregate-output-is-influence-weighted-sum-of-sectoral-shocks.md)
- [Second-order interconnectivity coefficient](second-order-interconnectivity-coefficient.md)
- [Cobb–Douglas input–output economy](cobb-douglas-input-output-economy.md)
- [Coefficient of variation of the degrees](coefficient-of-variation.md)
- [Influence vector](influence-vector.md)

## Proof depends on

- [Variance of a weighted sum of independent shocks](variance-of-a-weighted-sum-of-independent-shocks.md)
- [Neumann series for the Leontief inverse when row sums are below one](../../leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)

## Proof sketch

A proof must write out:

- $\operatorname{var} y_n \ge \underline\sigma^2 \|v_n\|_2^2$, from the [variance of a weighted sum of independent shocks](variance-of-a-weighted-sum-of-independent-shocks.md);
- a lower bound of $\|v_n\|_2$ by the norm of the first three terms of the Neumann series

    $$v_n = \frac{\alpha}{n} \sum_{k \ge 0} (1-\alpha)^k (W_n^{\top})^k \mathbf 1,$$

    using that all terms are nonnegative;

- the expansion of $\|(W_n^{\top})^2 \mathbf 1\|_2^2$ into the second-order degrees, and the comparison of the result with $\tau_2(W_n)$ and with $\sum_i (d^n_i)^2$.

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 3.4, Theorem 3, p. 1994, and its proof in Appendix B.
