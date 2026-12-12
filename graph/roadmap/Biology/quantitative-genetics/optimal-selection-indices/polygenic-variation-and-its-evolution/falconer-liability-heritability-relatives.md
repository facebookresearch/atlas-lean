# Falconer's heritability of liability from incidence in relatives

Under the liability-threshold model, the regression of relatives' liability on probands' liability is computable from prevalences in the population and among relatives, and dividing by the relationship coefficient gives the heritability of liability.

Let liability be standard normal with threshold $x_g$ giving population prevalence $K=1-\Phi(x_g)\in(0,1)$, let relatives of affected probands have prevalence $K_R$ with threshold deviate $x_r$ measured on the same scale, let $a_g=\varphi(x_g)/K$ be the mean liability of affected individuals, and let $R>0$ be the coefficient of relationship.

**Theorem (Falconer, 1965).** Under the hypotheses above the regression of relatives' liability on proband liability and the heritability of liability are

$$
b=\frac{x_g-x_r}{a_g},\qquad h^2=\frac{b}{R}.
$$

The estimate assumes normal liability among relatives with unchanged variance; corrections are needed when $b$ is large.

## Depends on

None.

## Proof depends on

- [Dempster–Lerner conversion from the observed to the liability scale](../../../statistical-genetics/ld-score-regression-and-summary-statistics/liability-scale-heritability-from-ld-score-regre/h2-eq-pop-liability-factor-mul.md)
- [Risch's recurrence-risk ratio](../../../statistical-genetics/family-based-and-pedigree-methods/risch-recurrence-risk-ratios-for-multilocus-trai/recurrence-ratio.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Liability-threshold model and truncated-normal means.
2. Regression of relatives' liability on proband liability.
3. Heritability estimator and its assumptions.

## Sources

- [D. S. Falconer, *The inheritance of liability to certain diseases, estimated from the incidence among relatives*, Annals of Human Genetics 29 (1965), 51-76](https://doi.org/10.1111/j.1469-1809.1965.tb00500.x)
