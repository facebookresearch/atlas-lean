# Berry-Haile nonparametric identification of differentiated-products markets

Berry and Haile showed that with market-level data, demand and marginal costs in differentiated-products markets are nonparametrically identified from an index structure for demand unobservables, connected substitutes and complete instruments, and that alternative models of firm conduct can be distinguished.

**Setting.** Markets $t$ with $J$ inside goods; observed product characteristics $x_t$, prices $p_t$ and shares $s_t$; demand $s_t=\sigma(\delta_t,p_t)$ with indices $\delta_{jt}=x_{jt}^{(1)}\beta_j+\xi_{jt}$ for a scalar characteristic $x^{(1)}_{jt}$ and demand unobservable $\xi_{jt}$. Assume $\sigma(\cdot,p)$ satisfies connected substitutes, and that instruments $z_t$ (excluded cost shifters or characteristics of other goods) satisfy $\mathbb{E}[\xi_{jt}\mid z_t]=0$ and completeness: $\mathbb{E}[B(s_t,p_t)\mid z_t]=0$ almost surely implies $B=0$ almost surely, for all functions $B$ with finite mean.

**Theorem (Berry and Haile 2014).** Normalize the coefficient of a known index shifter to $\beta_j=1$ in each equation and include that shifter in the exogenous conditioning variables. Under the stated completeness condition, there is at most one integrable inverse demand on the observed share-price support satisfying the conditional moment restriction

$$
\mathbb{E}\big[\sigma_j^{-1}(s_t,p_t)-x^{(1)}_{jt}\beta_j\ \big|\ z_t\big]=0,\qquad j=1,\dots,J.
$$

Given a specified conduct model with a nonsingular markup system, known ownership where needed, and identified demand derivatives on the relevant support, marginal costs are recovered from its first-order conditions. Supply-side functional identification and tests of conduct require the additional supply-side exclusion, support and rank conditions of Berry and Haile (2014); demand-side completeness alone does not imply them.

## Expansion

- Invert demand under connected substitutes to write $\xi_{jt}$ as a function of observables.
- Use completeness of instruments to obtain uniqueness of the inverse demand solving the conditional moment restriction.
- Recover marginal costs from first-order conditions and identify the cost function with supply-side instruments.

## Depends on

- [Berry-Gandhi-Haile connected substitutes and invertibility of demand](berry-gandhi-haile-demand-invertibility.md)
- [Completeness and bounded completeness of a conditional distribution](../../nonparametric-instrumental-variables/bounded-completeness-and-identification/bounded-completeness.md)

## Proof depends on

- [Identification of nonparametric IV regression through a Fredholm equation of the first kind](../../nonparametric-instrumental-variables/ill-posed-inverse-problem-of-nonparametric-iv/identification-through-the-normal-equation-operator.md)

## Sources

- S. T. Berry and P. A. Haile, Identification in differentiated products markets using market level data, Econometrica 82(5) (2014); original article, cited without a link.
- [Related record: S. T. Berry and P. A. Haile, Identification in Differentiated Products Markets, Annual Review of Economics (2016), a survey by the same authors](https://doi.org/10.1146/annurev-economics-080315-015050)
