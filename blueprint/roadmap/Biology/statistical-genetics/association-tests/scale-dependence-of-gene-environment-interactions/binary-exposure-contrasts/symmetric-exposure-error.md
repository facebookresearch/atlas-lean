# Symmetric exposure recording in balanced strata

Let $G,E,E^*,Y$ be binary, with both marker strata of positive probability. In each stratum $g$, assume $P(E=1\mid G=g)=1/2$. For the same $s\in[0,1]$ in both strata and both reference exposure categories, suppose $P(E^*=e\mid G=g,E=e)=s$ and $E^*$ is conditionally independent of $Y$ given $(G,E)$. Define $d_g$ as the exposed-minus-unexposed risk difference using $E$, and $d_g^*$ the corresponding difference using $E^*$. Then for each $g$, and consequently for their additive interactions,

$$
d_g^*=(2s-1)d_g,\qquad d_1^*-d_0^*=(2s-1)(d_1-d_0).
$$

## Proof idea

Fix $g$. Both recorded arms have probability $1/2$ within the stratum. Of the mass labeled 1, fractions $s$ and $1-s$ come from $E=1$ and $E=0$ respectively; for label 0 the fractions reverse. Conditional independence lets those two pieces retain the reference risks $r_{g1},r_{g0}$. The recorded risks are $s r_{g1}+(1-s)r_{g0}$ and $(1-s)r_{g1}+s r_{g0}$. Subtract. Zero-probability pieces contribute no mass, so the argument includes perfect recording and complete reversal.

## Exercise: remove balance

In one marker stratum let the reference exposure prevalence be $1/4$, let $s=3/4$ and $Y=E$. Misclassification can still be independent of $Y$ given $E$. The recorded positive arm has mass $3/16+3/16=3/8$, giving risk $1/2$. The recorded negative arm has mass $1/16+9/16=5/8$, giving risk $1/10$. Its recorded contrast is $2/5$, not the $1/2$ predicted by the balanced formula for a true difference of one. Sensitivity and specificity are not the posterior probabilities of the true labels in an arbitrary population.

## Depends on

- [Additive interaction of four conditional risks](four-cell-additive-contrast.md)
- [Conditional independence given a discrete variable](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md), with event $E^*=1$, outcome $Y$ and conditioning variable $(G,E)$.

## Proof depends on

- [Risk conditional on a supported stratum](../../../../epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/odds-ratio-collapsibility/stratum-risk.md)
- [Conditional independence given a discrete variable](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md)
- [Additive interaction of four conditional risks](four-cell-additive-contrast.md)

## Source

Keogh et al. (2020), [STRATOS guidance on measurement error and misclassification, Part 1, §2.2, Eq. (4), and §3.2.1, Eq. (14)](https://shawstat.org/wp-content/uploads/2021/03/STRATOS-ME-GuideancePart1-SIM2020.pdf). Equation (4) specifies the nondifferential binary classification model by sensitivity and specificity. Equation (14) gives the attenuation factor as positive predictive value plus negative predictive value minus one. Here both predictive values equal $s$. The source discusses a continuous response there, but the calculation is a difference of conditional means; for a binary indicator its mean is its risk. This is a specialization, not a universal bias correction.
