# How a misclassified binary exposure changes a mean difference

Consider one binary exposure $E$, its binary recording $E^*$ and an integrable continuous outcome $Y$. Suppose both values of $E$ and both values of $E^*$ have positive probability. Assume nondifferential recording: $E^*$ is independent of $Y$ conditional on $E$.

Let $m_e=\mathbb E[Y\mid E=e]$ and $m_j^*=\mathbb E[Y\mid E^*=j]$. In the single-covariate linear regressions (with intercept), the exposure coefficients are $\beta=m_1-m_0$ and $\beta^*=m_1^*-m_0^*$. Write $p=P(E=1\mid E^*=1)$ and $n=P(E=0\mid E^*=0)$ for the positive and negative predictive values. For $\beta\ne0$, the attenuation factor is

$$
\frac{\beta^*}{\beta}=p+n-1.
$$

## Proof idea

Partition each recorded arm by its reference exposure. Nondifferential recording lets a part with positive mass retain the corresponding mean $m_e$; parts of zero mass contribute nothing. This gives $m_1^*=p m_1+(1-p)m_0$ and $m_0^*=(1-n)m_1+n m_0$. Subtract the two mixtures and divide by the nonzero reference difference. The mixture calculation itself needs no division by $\beta$.

## Expansion

**Derived binary-outcome example, not the continuous-outcome statement above.** Return to the course's binary completion indicator and a recorded baseline marker $G$. Work separately in each positive-probability stratum $G=g$. Suppose reference exposure prevalence is $1/2$, and sensitivity and specificity both equal the same $s\in[0,1]$ in each stratum. Assume $E^*$ is independent of the outcome conditional on $(G,E)$.

Both recorded arms have probability $1/2$ within the stratum. Bayes' rule gives positive and negative predictive values both equal to $s$. Apply the mixture calculation directly to completion indicators: their conditional means are the risks $r_{g1}$ and $r_{g0}$. Subtract the two recorded risks to get $d_g^*=(2s-1)d_g$, where $d_g=r_{g1}-r_{g0}$ and $d_g^*$ compares the recorded arms. Subtract once more across marker strata: the recorded [additive interaction](four-cell-additive-contrast.md) is $(2s-1)(d_1-d_0)$. These multiplied identities include zero differences; they do not divide by them.

Statement prerequisites:

- [Conditional mean on an event](../../../../../Probability/causal-inference/confounding-bounds-and-sensitivity-analysis/standardization-identification-under-conditional/integral-cond-eq-inv-mul.md)
- [Positive predictive value](../../../../epidemiology/sensitivity-specificity-and-predictive-values/ppv.md); reverse both binary labels to obtain the negative predictive value.
- [Conditional independence given a discrete variable](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md), taking the event $E^*=1$ and conditioning on $E$.

Proof prerequisites:

- [Conditional mean on an event](../../../../../Probability/causal-inference/confounding-bounds-and-sensitivity-analysis/standardization-identification-under-conditional/integral-cond-eq-inv-mul.md)
- [Partition an integral over the fibres of a finite variable](../../../../../Probability/causal-inference/confounding-bounds-and-sensitivity-analysis/standardization-identification-under-conditional/integral-eq-sum-preimage.md)
- [Conditional independence given a discrete variable](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md)

## Exercise: remove balance

In one marker stratum let the reference exposure prevalence be $1/4$, let $s=3/4$ and $Y=E$. Misclassification can still be independent of $Y$ given $E$. The recorded positive arm has mass $3/16+3/16=3/8$, giving risk $1/2$. The recorded negative arm has mass $1/16+9/16=5/8$, giving risk $1/10$. Its recorded contrast is $2/5$, not the $1/2$ predicted by the balanced formula for a true difference of one. Sensitivity and specificity are not the posterior probabilities of the true labels in an arbitrary population.

## Source

Keogh et al. (2020), [STRATOS guidance, Part 1, §2.2, Eq. (4), and §3.2.1, Eq. (14)](https://shawstat.org/wp-content/uploads/2021/03/STRATOS-ME-GuideancePart1-SIM2020.pdf). The former specifies the classification model. The latter gives the predictive-value factor for a continuous response and one misclassified binary covariate. The expansion derives a separate consequence for risk differences by conditioning; it is not a claim that Eq. (14) is stated for a binary response.
