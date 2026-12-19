# Exact-fit decomposition of the synthetic control error

In the [synthetic control model](synthetic-control-estimator.md), let $\lambda^P$ be the $T_0 \times F$ matrix with rows $\lambda_1, \dots, \lambda_{T_0}$, and suppose weights $w_j^* \ge 0$ with $\sum_{j=2}^{J+1} w_j^* = 1$ reproduce the treated unit's pre-intervention outcomes and covariates exactly:

$$
\sum_{j=2}^{J+1} w_j^* Y_{jt} = Y_{1t} \quad (t = 1, \dots, T_0), \qquad \sum_{j=2}^{J+1} w_j^* Z_j = Z_1.
$$

**Theorem.** If $\sum_{t=1}^{T_0} \lambda_t'\lambda_t$ is nonsingular then, for every $t \in \{1, \dots, T\}$,

$$
Y^N_{1t} - \sum_{j=2}^{J+1} w_j^* Y^N_{jt} = \sum_{j=2}^{J+1} w_j^* \sum_{s=1}^{T_0} \lambda_t \Bigl(\sum_{n=1}^{T_0} \lambda_n'\lambda_n\Bigr)^{-1} \lambda_s' (\varepsilon_{js} - \varepsilon_{1s}) - \sum_{j=2}^{J+1} w_j^* (\varepsilon_{jt} - \varepsilon_{1t}).
$$

So for $t > T_0$ the error of the synthetic control estimator $\hat\alpha_{1t} - \alpha_{1t} = Y^N_{1t} - \sum_j w_j^* Y_{jt}$ is a fixed linear combination of transitory shocks: the exact fit to a pre-intervention trajectory removes the unobserved loadings $\mu_i$ and the covariate terms. Exact fit is possible only if the treated unit's pre-intervention outcomes and covariates lie in the convex hull of the controls'.

**Proof.** Since $\sum_j w_j^* = 1$, the factor model gives, for every $t$,

$$
\begin{aligned}
Y^N_{1t} - \sum_j w_j^* Y^N_{jt} &= \theta_t\bigl(Z_1 - \sum_j w_j^* Z_j\bigr) + \lambda_t\bigl(\mu_1 - \sum_j w_j^* \mu_j\bigr) \\
&\quad + \sum_j w_j^*(\varepsilon_{1t} - \varepsilon_{jt}).
\end{aligned}
$$

Before the intervention the observed outcomes are untreated, so exact fit and $\sum_j w_j^* Z_j = Z_1$ give

$$
0 = \lambda_s\bigl(\mu_1 - \sum_j w_j^* \mu_j\bigr) + \sum_j w_j^*(\varepsilon_{1s} - \varepsilon_{js})
$$

for $s = 1, \dots, T_0$. Multiplying by $\lambda_s'$, summing over $s$ and inverting $\sum_s \lambda_s'\lambda_s$ gives

$$
\mu_1 - \sum_j w_j^*\mu_j = \bigl(\sum_n \lambda_n'\lambda_n\bigr)^{-1}\sum_s \lambda_s' \sum_j w_j^*(\varepsilon_{js} - \varepsilon_{1s});
$$

substituting into the first identity yields the claim.

## Depends on

- [Synthetic control estimator under a linear factor model](synthetic-control-estimator.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof above is complete linear algebra (it is the first part of the source's Appendix B).

## Sources

- A. Abadie, A. Diamond and J. Hainmueller, "Synthetic control methods for comparative case studies: estimating the effect of California's tobacco control program", *Journal of the American Statistical Association* 105(490):493–505, 2010, <https://doi.org/10.1198/jasa.2009.ap08746>: Section 2.2, equations (1)–(3); Appendix B, the decomposition of $Y^N_{1t} - \sum_j w_j Y^N_{jt}$ and its specialization under exact fit.
