# Communication-efficient multi-center federated Cox survival inference (ODAC)

In multi-center biomedical survival studies across $M$ clinical sites where patient-level covariate records cannot be pooled, the One-Shot Distributed Algorithm for Cox regression (ODAC) constructs local second-order surrogate partial log-likelihoods from $O(p^2)$ aggregate risk-set moments per pooled distinct event time and combines the local surrogate estimates via inverse-variance weighted averaging.

Let $M \ge 1$ clinical sites hold $n_1, \dots, n_M$ independent right-censored patient records $(T_{mj}, \Delta_{mj}, X_{mj})$ ($N = \sum_{m=1}^M n_m$, covariates $X_{mj} \in \mathbb{R}^p$ with bounded support) following a Cox proportional hazards model with shared regression parameter $\beta^* \in \mathbb{R}^p$ and a common baseline hazard $\lambda_0(t)$, so the hazard at every site is $\lambda(t \mid x) = \lambda_0(t) \exp(x^\top \beta^*)$, with normalized log partial likelihoods $\ell_m(\beta) = \frac{1}{n_m} \sum_{j=1}^{n_m} \Delta_{mj} \bigl[X_{mj}^\top \beta - \log \sum_{i : T_{mi} \ge T_{mj}} \exp(X_{mi}^\top \beta)\bigr]$ (site $m$'s risk set) and $\ell_N(\beta) = \frac{1}{N} \sum_{m=1}^M \sum_{j=1}^{n_m} \Delta_{mj} \bigl[X_{mj}^\top \beta - \log \sum_{(k, i) : T_{ki} \ge T_{mj}} \exp(X_{ki}^\top \beta)\bigr]$ (pooled risk set), as in Duan et al. (2020), Eqs. (1)–(2). Unlike separable M-estimators, the pooled Cox partial log-likelihood $\ell_N(\beta)$ couples all sites inside the nonlinear risk-set denominator $\sum_{m=1}^M \sum_{j : T_{mj} \ge t} \exp(X_{mj}^\top \beta)$.

In **ODAC** (Duan et al. 2020, Materials and Methods, Eqs. 3–5), sites execute a non-iterative three-stage summary-statistic protocol without sharing patient-level covariates or individual record linkages (sharing only local estimates and variances $\hat{\beta}_m, \hat{V}_m, \tilde{\beta}_m, \tilde{V}_m$, the set of distinct pooled event times $T$, and aggregate risk-set moments at those times):

1. **Initialization:** each site $m \in \{1, \dots, M\}$ fits its local Cox estimate $\hat{\beta}_m$ and variance estimate $\hat{V}_m$ and broadcasts $(\hat{\beta}_m, \hat{V}_m)$ together with its set of unique event times, forming the inverse-variance-weighted pilot $\bar{\beta} = (\sum_{m=1}^M \hat{V}_m^{-1})^{-1} \sum_{m=1}^M \hat{V}_m^{-1} \hat{\beta}_m$ and pooled unique event times $T$.
2. **Local surrogate partial likelihood:** at each distinct event time $t \in T$, each site broadcasts the $O(p^2)$ aggregate risk-set moments $U_m(t; \bar{\beta})$, $W_m(t; \bar{\beta})$, and $Z_m(t; \bar{\beta})$ (0th, 1st, and 2nd covariate moments weighted by $\exp(X_{mj}^\top \bar{\beta})$ over $T_{mj} \ge t$). Using the resulting pooled derivatives $\nabla \ell_N(\bar{\beta})$ and $\nabla^2 \ell_N(\bar{\beta})$, each site $m$ constructs and maximizes its local second-order surrogate partial log-likelihood

$$
\tilde{\ell}_m(\beta) = \ell_m(\beta) + \bigl\langle \nabla \ell_N(\bar{\beta}) - \nabla \ell_m(\bar{\beta}),\, \beta \bigr\rangle + \frac{1}{2} (\beta - \bar{\beta})^\top \bigl(\nabla^2 \ell_N(\bar{\beta}) - \nabla^2 \ell_m(\bar{\beta})\bigr) (\beta - \bar{\beta})
$$

to obtain local surrogate estimate $\tilde{\beta}_m = \arg\max_\beta \tilde{\ell}_m(\beta)$ and variance estimate $\tilde{V}_m$.
3. **Evidence synthesis:** the final ODAC estimator combines all $M$ local surrogate estimates via inverse-variance weighted averaging, $\tilde{\beta}_{\mathrm{ODAC}} = (\sum_{m=1}^M \tilde{V}_m^{-1})^{-1} \sum_{m=1}^M \tilde{V}_m^{-1} \tilde{\beta}_m$, without communicating patient-level covariates across sites.

## Depends on

- [Communication-efficient surrogate likelihood (CSL) for multi-site M-estimation](one-shot-and-surrogate-likelihood-multi-site-estimation.md)
- [Cox partial likelihood](../../../nonparametric-survival/cox-proportional-hazards-model/partial-likelihood.md)
- [Cox score function](../../../nonparametric-survival/cox-proportional-hazards-model/cox-score.md)

## Proof depends on

- [Communication-efficient surrogate likelihood (CSL) for multi-site M-estimation](one-shot-and-surrogate-likelihood-multi-site-estimation.md)
- [Cox partial likelihood](../../../nonparametric-survival/cox-proportional-hazards-model/partial-likelihood.md)
- [Cox score function](../../../nonparametric-survival/cox-proportional-hazards-model/cox-score.md)

## Expansion

A good expansion states the ODAC construction as Duan et al. (2020) state it, with locators: the expressions of the pooled score and Hessian through the site aggregates $U_k(t)$, $W_k(t)$, $Z_k(t)$ (Materials and Methods, after Eq. (3), and the Supplementary Appendix), the surrogate likelihood (3), the estimators (4) and (5), the variance of the local surrogate estimator (Supplementary Appendix, Eq. S.5), and the evidence-synthesis step. It states a statistical guarantee for the ODAC estimator only as a cited source states and proves it.

## Sources

- R. Duan, C. Luo, M. J. Schuemie, J. Tong, C. J. Liang, H. H. Chang, M. R. Boland, J. Bian, H. Xu, J. H. Holmes, C. B. Forrest, S. C. Morton, J. A. Berlin, J. H. Moore, K. B. Mahoney, and Y. Chen, *Learning from local to global: An efficient distributed algorithm for modeling time-to-event data*, Journal of the American Medical Informatics Association 27 (2020), 1028–1036, [DOI:10.1093/jamia/ocaa044](https://doi.org/10.1093/jamia/ocaa044) ([PMC7647322](https://pmc.ncbi.nlm.nih.gov/articles/PMC7647322/)), Materials and Methods (Eqs. 1–5 and ODAC Algorithm) and Supplementary Appendix.
- M. I. Jordan, J. D. Lee, and Y. Yang, *Communication-efficient distributed statistical inference*, Journal of the American Statistical Association 114 (2019), 668–681, [DOI:10.1080/01621459.2018.1429274](https://doi.org/10.1080/01621459.2018.1429274) ([arXiv:1605.07689](https://arxiv.org/abs/1605.07689)), Section 3.
