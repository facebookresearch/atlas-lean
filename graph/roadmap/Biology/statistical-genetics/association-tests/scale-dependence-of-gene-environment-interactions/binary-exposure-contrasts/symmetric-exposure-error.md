# How a misclassified binary exposure changes a mean difference

Let $P$ be a probability measure, $E$ a measurable binary exposure, $E^*$ its measurable binary recording and $Y$ a measurable, integrable real outcome. Suppose $P(E=e)>0$ and $P(E^*=j)>0$ for all $e,j\in\{0,1\}$. Assume nondifferential recording: the event $E^*=1$ is conditionally independent of $Y$ given $E$, that is, $P(E^*=1,\,Y\in B,\,E=e)\,P(E=e)=P(E^*=1,\,E=e)\,P(Y\in B,\,E=e)$ for every measurable set $B$ and each $e$.

Let $m_e=\mathbb E[Y\mid E=e]$ and $m_j^*=\mathbb E[Y\mid E^*=j]$, and define $\beta=m_1-m_0$ and $\beta^*=m_1^*-m_0^*$. Let $\pi=P(E=1)$, $se=P(E^*=1\mid E=1)$ and $sp=P(E^*=0\mid E=0)$, and let

$$
p=\frac{\pi\,se}{\pi\,se+(1-\pi)(1-sp)},\qquad n=\frac{(1-\pi)\,sp}{(1-\pi)\,sp+\pi\,(1-se)}
$$

be the positive and negative predictive values. If $\beta\ne0$, then

$$
\frac{\beta^*}{\beta}=p+n-1.
$$

## Expansion

Related: [additive interaction](four-cell-additive-contrast.md).

Statement prerequisites:

- [Conditional mean on an event](../../../../../Probability/causal-inference/confounding-bounds-and-sensitivity-analysis/standardization-identification-under-conditional/integral-cond-eq-inv-mul.md)
- [Positive predictive value](../../../../epidemiology/sensitivity-specificity-and-predictive-values/ppv.md); reverse both binary labels to obtain the negative predictive value.
- [Conditional independence given a discrete variable](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md), taking the event $E^*=1$ and conditioning on $E$.

Proof prerequisites:

- [Conditional mean on an event](../../../../../Probability/causal-inference/confounding-bounds-and-sensitivity-analysis/standardization-identification-under-conditional/integral-cond-eq-inv-mul.md)
- [Partition an integral over the fibres of a finite variable](../../../../../Probability/causal-inference/confounding-bounds-and-sensitivity-analysis/standardization-identification-under-conditional/integral-eq-sum-preimage.md)
- [Conditional independence given a discrete variable](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md)

## Source

Keogh et al. (2020), [STRATOS guidance, Part 1, §2.2, Eq. (4), and §3.2.1, Eq. (14)](https://shawstat.org/wp-content/uploads/2021/03/STRATOS-ME-GuideancePart1-SIM2020.pdf). The former specifies the classification model. The latter gives the predictive-value factor for a continuous response and one misclassified binary covariate.
