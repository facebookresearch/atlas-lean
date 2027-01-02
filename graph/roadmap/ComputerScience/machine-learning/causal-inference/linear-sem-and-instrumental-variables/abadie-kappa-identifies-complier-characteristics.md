# Abadie's kappa: complier characteristics are identified by instrument weighting

Under the local average treatment effect assumptions with covariates, any characteristic of compliers is identified by reweighting the whole sample with Abadie's kappa built from the treatment, the instrument and its propensity.

**Theorem (Abadie's kappa).** Let $Z\in\{0,1\}$ be an instrument, $D(0),D(1)\in\{0,1\}$ potential treatments, $Y(0),Y(1)$ potential outcomes and $X$ covariates, with observed $D=D(Z)$, $Y=Y(D)$. Assume, conditional on $X$: independence of $Z$ from $(Y(0),Y(1),D(0),D(1))$, monotonicity $D(1)\ge D(0)$, a first stage $P(D(1)>D(0)\mid X)>0$, and overlap $0<\pi(X)<1$ with $\pi(X)=P(Z=1\mid X)$. Let

$$
\kappa=1-\frac{D(1-Z)}{1-\pi(X)}-\frac{(1-D)\,Z}{\pi(X)} .
$$

Then for any measurable $g$ with $\mathbb E|g(Y,D,X)|<\infty$,

$$
\mathbb E\big[g(Y,D,X)\mid D(1)>D(0)\big]=\frac{\mathbb E[\kappa\,g(Y,D,X)]}{P(D(1)>D(0))},\qquad P(D(1)>D(0))=\mathbb E[\kappa].
$$

## Expansion

Given $X$, the population splits into always-takers, never-takers and compliers. Condition on $X$, on this type and on the potential outcomes: then $D(1-Z)/(1-\pi)$ has conditional expectation equal to the always-taker indicator and $(1-D)Z/\pi$ to the never-taker indicator, so $\kappa$ has conditional mean zero for always-takers and never-takers, for whom $g(Y,D,X)$ is then fixed, and equals $1$ for compliers. Iterating expectations gives the formula. A good expansion adds pages for compliance types with covariates, the conditional expectations of the two correction terms, and the use of kappa in complier regression models.

## Depends on

- [Compliers in a potential-outcomes model](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/compliers.md)
- [Exclusion restriction for an instrument](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/exclusion.md)
- [Reduced form: outcome difference is the complier-weighted effect](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/arm-mean-outcome-sub.md)
- [First stage: treatment-rate difference equals complier share](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/arm-mean-treated-sub.md)

## Proof depends on

- [Compliers in a potential-outcomes model](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/compliers.md)
- [Exclusion restriction for an instrument](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/exclusion.md)
- [First stage: treatment-rate difference equals complier share](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/arm-mean-treated-sub.md)

## Sources

- A. Abadie, *Semiparametric instrumental variable estimation of treatment response models*, Journal of Econometrics 113(2):231-263, 2003. Theorem 3.1. <https://doi.org/10.1016/S0304-4076(02)00201-4>
