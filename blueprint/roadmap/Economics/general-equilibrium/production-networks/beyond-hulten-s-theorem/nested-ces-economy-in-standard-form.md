# Nested-CES economy in standard form

A *CES economy in standard form* has:

- $N + 1$ reproducible producers, indexed $0, 1, \dots, N$, where producer $0$ is final demand;
- $F$ factors, indexed $N+1, \dots, N+F$;
- input-output parameters $\omega = (\omega_{ij})$ with $\omega_{ij} \in [0, 1]$ and $\sum_{j=1}^{N+F} \omega_{ij} = 1$ for $0 \le i \le N$, with $\omega_{fj} = 0$ and $\omega_{0f} = 0$ for factors $f$ (final demand buys no factor directly), and $\omega_{i0} = 0$ for every $i$;
- elasticities of substitution $\theta_i > 0$ for $0 \le i \le N$, with $\theta_i \ne 1$ (the Cobb–Douglas case is the limit $\theta_i \to 1$);
- normalizing constants $\bar y_i$ and $\bar x_{ij}$ for outputs and input quantities.

Factors are endowments, $y_f = \bar y_f$. Reproducible producer $i$, with Hicks-neutral technology $A_i$, produces

$$\frac{y_i}{\bar y_i} = A_i \Bigl(\sum_{j=1}^{N+F} \omega_{ij} \Bigl(\frac{x_{ij}}{\bar x_{ij}}\Bigr)^{\frac{\theta_i - 1}{\theta_i}}\Bigr)^{\frac{\theta_i}{\theta_i - 1}}$$

from inputs $x_{ij}$. Aggregate output is $Y/\bar Y = y_0/\bar y_0$. Markets clear: $y_i = \sum_{j=0}^{N} x_{ji}$ for every good and factor $i \ge 1$.

At the steady state:

- the *input-output matrix* $\Omega$ has entries $\Omega_{ij} = p_j x_{ij}/(p_i y_i)$, expenditure by $i$ on $j$ as a share of $i$'s sales, and the *Leontief inverse* is $\Psi = (I - \Omega)^{-1}$;
- for vectors $u, v$ indexed by producers and factors, and a producer $k$, the *input-output covariance* is

    $$\operatorname{Cov}_{\Omega^{(k)}}(u, v) = \sum_{l} \Omega_{kl}\, u_l v_l - \Bigl(\sum_l \Omega_{kl} u_l\Bigr)\Bigl(\sum_l \Omega_{kl} v_l\Bigr),$$

    the covariance of $u$ and $v$ under the probability vector given by $k$'s row of $\Omega$, and

    $$\operatorname{Var}_{\Omega^{(k)}}(u) = \operatorname{Cov}_{\Omega^{(k)}}(u, u).$$

Write $\Psi_{(i)}$ for the $i$th column of $\Psi$.

Any nested-CES economy with a representative consumer can be put in this form by treating each CES aggregator as a producer. Such an economy is an [efficient production economy with Hicks-neutral productivity](efficient-production-economy-with-hicks-neutral-productivity.md).

## Depends on

- [Efficient production economy with Hicks-neutral productivity](efficient-production-economy-with-hicks-neutral-productivity.md)

## Proof depends on

None.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4, the standard form, footnote 26, and Definitions 3 and 4. Locators are to NBER Working Paper 23145, revised September 2018, pp. 22–24.
