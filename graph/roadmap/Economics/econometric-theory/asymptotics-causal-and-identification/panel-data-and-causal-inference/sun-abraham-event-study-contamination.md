# Sun-Abraham contamination of event-study coefficients

Sun and Abraham showed that with staggered adoption and heterogeneous effects, a two-way fixed effects event-study coefficient mixes cohort effects from its own relative period with effects from other included and excluded periods, and proposed an interaction-weighted estimator that avoids this contamination.

**Setting.** Units $i$, periods $t=0,\dots,T$, absorbing treatment first received at $E_i\in\{1,\dots,T\}\cup\{\infty\}$, with $E_i=\infty$ never treated. Cohort effects are $CATT_{e,\ell}=\mathbb{E}[Y_{i,e+\ell}-Y^\infty_{i,e+\ell}\mid E_i=e]$. Assume parallel trends in $Y^\infty$ across cohorts and no anticipation, $CATT_{e,\ell}=0$ for $\ell<0$. The event-study regression is $Y_{it}=\alpha_i+\lambda_t+\sum_{\ell\in g}\mu_\ell 1\{t-E_i=\ell\}+v_{it}$ with included set $g$ and excluded relative periods $g^{excl}$; $\mu_\ell$ denotes its population coefficient.

**Theorem (Sun and Abraham 2021).** Under parallel trends,

$$
\mu_\ell=\sum_e\omega^\ell_{e,\ell}CATT_{e,\ell}+\sum_{\ell'\in g,\ \ell'\neq\ell}\sum_e\omega^\ell_{e,\ell'}CATT_{e,\ell'}+\sum_{\ell'\in g^{excl}}\sum_e\omega^\ell_{e,\ell'}CATT_{e,\ell'},
$$

where the weights are population coefficients of auxiliary regressions of cohort-by-relative-period indicators on the included indicators and fixed effects, with $\sum_e\omega^\ell_{e,\ell}=1$, $\sum_e\omega^\ell_{e,\ell'}=0$ for $\ell'\in g\setminus\{\ell\}$ and $\sum_{\ell'\in g^{excl}}\sum_e\omega^\ell_{e,\ell'}=-1$, provided the included indicator design residualized on the fixed effects has full column rank. The interaction-weighted estimator averages identified cohort-specific effects using cohort shares among the included cohorts at $\ell$. Use comparisons with a never-treated cohort or with a last-treated cohort only while that comparison cohort remains untreated, and require positive cohort shares for the comparisons.

## Depends on

- [de Chaisemartin-D'Haultfoeuille TWFE negative-weights decomposition](twfe-negative-weights-decomposition.md)
- [Linear unobserved-effects panel model](linear-unobserved-effects-panel-model.md)

## Proof depends on

None.

## Sources

- [L. Sun and S. Abraham, Estimating dynamic treatment effects in event studies with heterogeneous treatment effects, Journal of Econometrics 225 (2021), 175-199](https://doi.org/10.1016/j.jeconom.2020.09.006)
