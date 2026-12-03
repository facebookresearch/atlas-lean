# Network covariance identity with markups

In a [production network with markups](production-network-with-markups.md), index goods and factors together by $1, \dots, N+F$, with markups $\mu_j > 0$ (set $\mu_j = 1$ for factors, whose rows of $\Omega$ and $\tilde\Omega$ are zero). Write $\delta$ for the Kronecker delta. Suppose final demand buys a single good $h$, so $b = e_h$, as in the standard form where final demand is its own producer. Then $\lambda^{\top} = e_h^{\top}\Psi$ and $\tilde\lambda^{\top} = e_h^{\top}\tilde\Psi$.

The covariance $\operatorname{Cov}_{\tilde\Omega^{(j)}}$ is as in [input-output covariance with markups](input-output-covariance-with-markups.md), extended to any two vectors, and it is $0$ for a row $j$ that is zero.

**Theorem.** For all indices $k, l$ (goods or factors),

$$\sum_j \lambda_j \mu_j^{-1} \operatorname{Cov}_{\tilde\Omega^{(j)}}\bigl(\tilde\Psi_{(k)}, \Psi_{(l)}\bigr) = \lambda_l \tilde\Psi_{lk} + \lambda_k(\Psi_{kl} - \delta_{kl}) - \lambda_l \tilde\lambda_k.$$

When $\lambda_k, \lambda_l > 0$, this equals the source's form

$$\lambda_l\lambda_k\Bigl[\frac{\tilde\Psi_{lk} - \delta_{lk}}{\lambda_k} + \frac{\Psi_{kl} - \delta_{kl}}{\lambda_l} + \frac{\delta_{lk}}{\lambda_k} - \frac{\tilde\lambda_k}{\lambda_k}\Bigr].$$

**Proof.** By definition of the covariance and $\tilde\Omega_{jm} = \mu_j \Omega_{jm}$, the left side is

$$\sum_j \lambda_j \sum_m \Omega_{jm} \tilde\Psi_{mk} \Psi_{ml} - \sum_j \lambda_j \mu_j^{-1} (\tilde\Omega\tilde\Psi)_{jk}\,(\tilde\Omega\Psi)_{jl}.$$

Three identities simplify it:

- $(I - \tilde\Omega)\tilde\Psi = I$ gives $(\tilde\Omega\tilde\Psi)_{jk} = \tilde\Psi_{jk} - \delta_{jk}$.
- $(I - \Omega)\Psi = I$ gives

    $$(\tilde\Omega\Psi)_{jl} = \mu_j(\Omega\Psi)_{jl} = \mu_j(\Psi_{jl} - \delta_{jl}).$$

- $\lambda^{\top}(I - \Omega) = b^{\top}$ gives $\sum_j \lambda_j \Omega_{jm} = \lambda_m - b_m$.

Hence the left side is

$$\sum_m (\lambda_m - b_m)\tilde\Psi_{mk}\Psi_{ml} - \sum_j \lambda_j (\tilde\Psi_{jk} - \delta_{jk})(\Psi_{jl} - \delta_{jl}).$$

Expanding the second sum, its $\lambda_j \tilde\Psi_{jk}\Psi_{jl}$ terms cancel the first sum's $\lambda_m \tilde\Psi_{mk}\Psi_{ml}$ terms. This leaves

$$-\sum_m b_m \tilde\Psi_{mk}\Psi_{ml} + \lambda_k \Psi_{kl} + \lambda_l \tilde\Psi_{lk} - \lambda_k \delta_{kl}.$$

With $b = e_h$,

$$\sum_m b_m \tilde\Psi_{mk}\Psi_{ml} = \tilde\Psi_{hk}\Psi_{hl} = \tilde\lambda_k \lambda_l,$$

which gives the stated right side. Multiplying out the bracket of the source's form gives the same expression: the terms $\pm\lambda_l\delta_{lk}$ cancel. ∎

Without the single-final-good assumption, the same computation leaves $\sum_m b_m \tilde\Psi_{mk}\Psi_{ml}$ in place of $\tilde\lambda_k\lambda_l$. The two differ by the covariance of $\tilde\Psi_{(k)}$ and $\Psi_{(l)}$ under $b$.

## Depends on

- [Production network with markups](production-network-with-markups.md)
- [Input-output covariance with markups](input-output-covariance-with-markups.md)

## Proof depends on

None.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Appendix D, Lemma 2 and equation (58), read from the rendered page. Locators are to NBER Working Paper 24007, revised October 2020, page 69.
