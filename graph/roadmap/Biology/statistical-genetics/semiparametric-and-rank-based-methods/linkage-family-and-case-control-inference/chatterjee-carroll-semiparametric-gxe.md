# Semiparametric case-control analysis under gene-environment independence

If genotype and environment are independent in the population, the retrospective case-control likelihood with an unspecified environment distribution profiles to an explicit conditional likelihood of disease status and genotype given environment, giving consistent and more efficient odds-ratio estimates.

Let disease follow $\operatorname{logit}\Pr(D=1\mid G,E)=\beta_0+m(G,E;\beta)$, let $G$ and $E$ be independent in the source population with $G$ discrete with parametric law $f_\theta$ and $E$ unrestricted, let the population disease probability be $\pi_1\in(0,1)$, $\pi_0=1-\pi_1$, and let $n_1$ cases and $n_0$ controls be sampled retrospectively; put $\kappa=\beta_0+\log\{n_1\pi_0/(n_0\pi_1)\}$.

**Theorem (Chatterjee and Carroll, 2005).** Under the hypotheses above the profile retrospective likelihood is $\prod_iP^\ast(d_i,g_i\mid e_i)$ with

$$
P^\ast(d,g\mid e)=\frac{\exp\{d(\kappa+m(g,e;\beta))\}\,f_\theta(g)\big/\bigl(1+\exp\{\beta_0+m(g,e;\beta)\}\bigr)}{\sum_{g'}\sum_{d'\in\{0,1\}}\exp\{d'(\kappa+m(g',e;\beta))\}\,f_\theta(g')\big/\bigl(1+\exp\{\beta_0+m(g',e;\beta)\}\bigr)},
$$

and its maximizer is consistent and asymptotically normal, with smaller variance for interaction parameters than prospective logistic regression. Under the rare-disease approximation $1+\exp\{\beta_0+m\}\approx1$ the normalizing factors drop out.

## Depends on

None.

## Proof depends on

- [Prentice–Pyke: prospective logistic analysis of case–control data](../../../epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/prentice-pyke-prospective-logistic-analysis-of-case-control-data.md)
- [Case-only odds ratio under non-case independence](../../../epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/case-only-interaction/odds-ratio-interaction-eq-case-only.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Retrospective likelihood with G-E independence.
2. Profiling out the nonparametric environment distribution.
3. Asymptotics and efficiency gains.

## Sources

- [N. Chatterjee and R. J. Carroll, *Semiparametric maximum likelihood estimation exploiting gene-environment independence in case-control studies*, Biometrika 92 (2005), 399-418](https://doi.org/10.1093/biomet/92.2.399)
