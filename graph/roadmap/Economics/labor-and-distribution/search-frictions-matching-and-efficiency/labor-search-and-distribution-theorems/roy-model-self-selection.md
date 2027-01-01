# Roy model of self-selection and earnings

When workers pick the sector paying more and sectoral log skills are jointly normal, observed sectoral earnings are truncated selections with closed-form means, at least one sector is positively selected, and the variance of log earnings within a sector weakly falls, strictly unless that sector's covariance term is zero.

**Setting.** Potential log earnings $(\varepsilon_1,\varepsilon_2)$ are bivariate normal with means $\mu_1,\mu_2$, variances $\sigma_1^{2},\sigma_2^{2}>0$ and correlation $\rho\in(-1,1)$. A worker enters sector $1$ if and only if $\varepsilon_1>\varepsilon_2$. Let $\sigma_d^{2}=\sigma_1^{2}+\sigma_2^{2}-2\rho\sigma_1\sigma_2>0$, $c=(\mu_1-\mu_2)/\sigma_d$, and let $\phi,\Phi$ be the standard normal density and distribution function.

**Theorem (Roy 1951; Heckman and Honore 1990).** The share in sector $1$ is $\Phi(c)$ and

$$
\mathbb{E}[\varepsilon_1\mid\varepsilon_1>\varepsilon_2]=\mu_1+\frac{\sigma_1^{2}-\rho\sigma_1\sigma_2}{\sigma_d}\,\frac{\phi(c)}{\Phi(c)},\qquad \mathbb{E}[\varepsilon_2\mid\varepsilon_2\ge\varepsilon_1]=\mu_2+\frac{\sigma_2^{2}-\rho\sigma_1\sigma_2}{\sigma_d}\,\frac{\phi(c)}{1-\Phi(c)}.
$$

Since the two covariance terms sum to $\sigma_d^{2}>0$, at least one sector is positively selected. Within sector $1$,

$$
\operatorname{Var}(\varepsilon_1\mid\varepsilon_1>\varepsilon_2)=\sigma_1^{2}-\frac{(\sigma_1^{2}-\rho\sigma_1\sigma_2)^{2}}{\sigma_d^{2}}\,\kappa(c),\qquad \kappa(c)=\frac{\phi(c)}{\Phi(c)}\left(\frac{\phi(c)}{\Phi(c)}+c\right)\in(0,1),
$$

so selection strictly lowers within-sector variance whenever $\sigma_1^{2}\ne\rho\sigma_1\sigma_2$, and symmetrically for sector $2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Roy (1951), Some Thoughts on the Distribution of Earnings, Oxford Economic Papers 3, 135-146](https://doi.org/10.1093/oxfordjournals.oep.a041827)
- [Heckman and Honore (1990), The Empirical Content of the Roy Model, Econometrica 58, 1121](https://doi.org/10.2307/2938303)
