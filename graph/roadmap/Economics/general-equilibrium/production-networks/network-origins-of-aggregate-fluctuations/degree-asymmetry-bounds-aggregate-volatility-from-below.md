# Degree asymmetry bounds aggregate volatility from below

Consider a sequence of [Cobb–Douglas input–output economies](cobb-douglas-input-output-economy.md) $\mathcal E_n$ indexed by the number of sectors $n$, with one labor share $\alpha \in (0,1)$, input–output matrices $W_n$ with nonnegative entries and unit row sums, degrees $d^n_i$, coefficients of variation $CV_n$ and influence vectors $v_n$, and aggregate output $y_n = v_n^{\top} \varepsilon_n$. Assume that for each $n$ the log shocks $\varepsilon_{1n}, \dots, \varepsilon_{nn}$ are independent with $\mathbb E\, \varepsilon_{in} = 0$ and

$$\operatorname{var}(\varepsilon_{in}) \in (\underline\sigma^2, \overline\sigma^2),$$

where $0 < \underline\sigma < \overline\sigma$ do not depend on $n$ or $i$. Write $a_n = \Omega(b_n)$ for $\liminf_{n} a_n / b_n > 0$.

**Theorem.**

$$(\operatorname{var} y_n)^{1/2} = \Omega\Bigl(\frac1n \Bigl(\sum_{i=1}^n (d^n_i)^2\Bigr)^{1/2}\Bigr) \qquad\text{and}\qquad (\operatorname{var} y_n)^{1/2} = \Omega\Bigl(\frac{1 + CV_n}{\sqrt n}\Bigr).$$

## Depends on

- [Cobb–Douglas input–output economy](cobb-douglas-input-output-economy.md)
- [Degree of a sector](degree.md)
- [Coefficient of variation of the degrees](coefficient-of-variation.md)
- [Influence vector](influence-vector.md)
- [Aggregate output is an influence-weighted sum of sectoral shocks](aggregate-output-is-influence-weighted-sum-of-sectoral-shocks.md)

## Proof depends on

- [Neumann series for the Leontief inverse when row sums are below one](../../leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)
- [Variance of a weighted sum of independent shocks](variance-of-a-weighted-sum-of-independent-shocks.md)

## Proof sketch

A proof page writes

$$\operatorname{var} y_n = \sum_i v_{in}^2 \operatorname{var} \varepsilon_{in} \ge \underline\sigma^2 \|v_n\|_2^2$$

from the [variance of a weighted sum of independent shocks](variance-of-a-weighted-sum-of-independent-shocks.md); bounds $\|v_n\|_2$ from below by the norm of the first-order term $\frac{\alpha}{n}(\mathbf 1 + (1-\alpha) d^n)$ of the Neumann series of $[I - (1-\alpha) W_n^{\top}]^{-1}$, all of whose terms are nonnegative; and compares that norm with the two right-hand sides, using $\sum_i d^n_i = n$.

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 2 (the economy (1)–(2), Assumption 1, the degree, equations (3)–(5)), Section 3 (Assumption 2, equation (6), Definition 1 and Theorem 2) and Appendices A and C.
