# Farrington's screening method for vaccine effectiveness

If a proportion $PCV$ of cases are vaccinated and vaccine coverage is $PPV$, vaccine effectiveness satisfies the population identity $VE=1-\frac{PCV}{1-PCV}\cdot\frac{1-PPV}{PPV}$, equivalently $\operatorname{logit}PCV=\operatorname{logit}PPV+\ln(1-VE)$, the basis of logistic regression with offset.

Let a population have vaccination coverage $PPV\in(0,1)$, let vaccinated and unvaccinated individuals develop disease with risks $p_v\ge 0$ and $p_u>0$ over the study period, and define $VE=1-p_v/p_u$. Let $PCV$ be the proportion of cases that are vaccinated, assumed in $(0,1)$.

**Theorem (Farrington, 1993).** Under the hypotheses above, by Bayes' rule $PCV=\frac{PPV\,p_v}{PPV\,p_v+(1-PPV)\,p_u}$, and hence

$$
VE=1-\frac{PCV}{1-PCV}\cdot\frac{1-PPV}{PPV},\qquad \operatorname{logit}PCV=\operatorname{logit}PPV+\ln(1-VE).
$$

If, conditionally on being cases, the vaccination statuses of $n$ cases in a stratum are independent Bernoulli$(PCV)$ variables, then $\ln(1-VE)$ is the coefficient of a logistic regression with offset $\operatorname{logit}PPV$; its maximum-likelihood estimate $\operatorname{logit}\hat p-\operatorname{logit}PPV$, with $\hat p$ the observed proportion, is finite exactly when $0<\hat p<1$, and with several strata sharing a common $VE$ the pooled estimate is consistent as the numbers of cases grow.

## Depends on

None.

## Proof depends on

- [Bayes' rule for discrete observations](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/bayes-rule/posterior-eq-bayes-posterior.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Composition of cases by vaccination status via Bayes' rule.
2. Screening identity and its logit form.
3. Bernoulli sampling model, logistic regression with offset, finiteness of the estimate and pooling over strata.

## Sources

- [C. P. Farrington, *Estimation of Vaccine Effectiveness Using the Screening Method*, International Journal of Epidemiology 22 (1993), 742-746](https://doi.org/10.1093/ije/22.4.742)
