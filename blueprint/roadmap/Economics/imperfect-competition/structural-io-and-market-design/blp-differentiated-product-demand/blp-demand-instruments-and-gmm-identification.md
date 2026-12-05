# BLP demand inversion and instrumental-variable identification under endogenous prices

Inverting observed market shares recovers each product's unobserved demand shifter $\xi_j(\theta)$ as an explicit function of the parameters, allowing mean-independence against rival-product characteristic instruments to identify price sensitivity and taste heterogeneity despite price endogeneity.

Consider a [BLP random-coefficients logit demand model](random-coefficients-logit-demand-model.md) observed across markets $t = 1, \dots, T$ where prices $p_{jt}$ are endogenous ($\mathbb{E}[\xi_{jt} p_{jt}] \neq 0$ because firms observe $\xi_{jt}$ before setting Bertrand–Nash prices). Assume exogenous non-price product characteristics $X_t = (x_{1t}, \dots, x_{Jt})$ satisfy conditional mean independence $\mathbb{E}[\xi_{jt} \mid X_t] = 0$, and let $Z_{jt} = h_j(X_t) \in \mathbb{R}^m$ be BLP instruments (including own characteristics, sums of rival-product characteristics, and sums of same-firm other-product characteristics).

**Theorem (Berry–Levinsohn–Pakes 1995; Berry–Haile 2014).** Using the unique [mean-utility inverse](berry-mean-utility-inversion-uniqueness.md) $\delta_{jt}(s_t^{\mathrm{obs}}; \theta_2)$, define the structural unobservable

$$
\xi_{jt}(\beta, \alpha, \theta_2) = \delta_{jt}(s_t^{\mathrm{obs}}; \theta_2) - x_{jt}^\top \beta + \alpha p_{jt}.
$$

At the true parameter $(\beta_0, \alpha_0, \theta_{2,0})$, the unconditional moment conditions $\mathbb{E}[Z_{jt} \xi_{jt}(\beta_0, \alpha_0, \theta_{2,0})] = 0$ hold, concentrating out the linear parameters $(\beta, \alpha)$ as closed-form linear IV functions of $\theta_2$. Under rank and completeness conditions on the variation of rival-product characteristics (which shift equilibrium markups via [Bertrand–Nash pricing](blp-multiproduct-bertrand-nash-pricing.md)), $(\beta_0, \alpha_0, \theta_{2,0})$ is identified and consistently estimable by GMM.

## Depends on

- [BLP random-coefficients logit differentiated-product demand model](random-coefficients-logit-demand-model.md)
- [Berry mean-utility inversion and uniqueness of differentiated-product demand](berry-mean-utility-inversion-uniqueness.md)
- [Multiproduct Bertrand–Nash markup pricing in BLP equilibrium](blp-multiproduct-bertrand-nash-pricing.md)

## Proof depends on

- [Berry mean-utility inversion and uniqueness of differentiated-product demand](berry-mean-utility-inversion-uniqueness.md)
- [BLP contraction mapping theorem for demand inversion](blp-contraction-mapping-theorem.md)

## Expansion

Decomposing structural BLP identification into self-contained steps requires:

- **Linear-parameter concentration:** proving that for fixed $\theta_2$, minimizing the GMM quadratic form over $(\beta, \alpha)$ has a closed-form 2SLS/GMM solution $(\hat{\beta}(\theta_2), \hat{\alpha}(\theta_2))$.
- **Full-rank / completeness identification of $\theta_2$:** stating sufficient variation in rival product characteristics (shifting prices and inside shares independently of $\xi$) so that $\mathbb{E}[Z_{jt} \xi_{jt}(\theta)] = 0$ has a unique solution at $\theta_0$ (Berry–Haile 2014, Theorems 1–2).
- **Simulation error control:** accounting for Monte Carlo integration noise when $s(\delta; \theta_2)$ is approximated by $R$ random taste draws.

## Sources

- Steven Berry, James Levinsohn, and Ariel Pakes, "Automobile Prices in Market Equilibrium", *Econometrica* 63(4):841–890, 1995, [doi:10.2307/2171802](https://doi.org/10.2307/2171802), Sections 4–5 (pp. 856–867).
- Steven T. Berry and Philip A. Haile, "Identification in Differentiated Products Markets Using Market Level Data", *Econometrica* 82(5):1749–1797, 2014, [doi:10.3982/ECTA9027](https://doi.org/10.3982/ECTA9027), Sections 3–4 (Theorems 1–2, pp. 1759–1772).
- Steven T. Berry, "Estimating Discrete-Choice Models of Product Differentiation", *The RAND Journal of Economics* 25(2):242–262, 1994, [doi:10.2307/2555829](https://doi.org/10.2307/2555829), Section 4 (pp. 250–254).
