# Manski-Pepper bounds under monotone instrumental variables

If mean potential outcomes are monotone in an observed instrument, sharp bounds on each conditional mean outcome take suprema of lower worst-case bounds below and infima of upper bounds above.

**Theorem (Manski–Pepper).** Let potential outcomes $Y(t)$ take values in $[K_0,K_1]$, let $t$ be a treatment value, $Z$ the realized treatment with consistency $Y=Y(Z)$, and $V$ a real-valued covariate with finite support. $V$ is a monotone instrumental variable if $u_1\le u_2$ implies $\mathbb E[Y(t)\mid V=u_1]\le\mathbb E[Y(t)\mid V=u_2]$. Let

$$
\mathrm{LB}(u)=\mathbb E[Y\mathbf 1\{Z=t\}\mid V=u]+K_0P(Z\neq t\mid V=u),\qquad \mathrm{UB}(u)=\mathbb E[Y\mathbf 1\{Z=t\}\mid V=u]+K_1P(Z\neq t\mid V=u).
$$

Under the MIV assumption, for every $u$ in the support,

$$
\sup_{u_1\le u}\mathrm{LB}(u_1)\ \le\ \mathbb E[Y(t)\mid V=u]\ \le\ \inf_{u_2\ge u}\mathrm{UB}(u_2),
$$

these bounds are sharp, and $\mathbb E[Y(t)]$ is bounded by averaging them over the law of $V$. If the lower bound exceeds the upper bound for some $u$, the MIV assumption is refuted.

## Expansion

Within each stratum $V=u$ the worst-case bounds hold; monotonicity carries a lower bound at $u_1\le u$ up to $u$ and an upper bound at $u_2\ge u$ down to $u$. Sharpness constructs potential-outcome distributions attaining the envelope while keeping means monotone. A good expansion adds pages for worst-case bounds within strata, the MIV envelope, and the combination with monotone treatment response.

## Depends on

- [Sharpness of the no-assumption bounds](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/manski-treatment-bounds/bounds-sharp.md)

## Proof depends on

- [Sharpness of the no-assumption bounds](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/manski-treatment-bounds/bounds-sharp.md)

## Sources

- C. F. Manski, J. V. Pepper, *Monotone instrumental variables: with an application to the returns to schooling*, Econometrica 68(4):997-1010, 2000. Proposition 1 and Corollary (MIV and MTR-MIV bounds). <https://doi.org/10.1111/1468-0262.00144>
