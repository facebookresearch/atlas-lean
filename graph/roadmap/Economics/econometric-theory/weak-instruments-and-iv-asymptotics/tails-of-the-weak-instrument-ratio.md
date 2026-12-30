# Polynomial lower tail bound for the absolute weak-instrument ratio

Let $V,E$ be jointly Gaussian in $\mathbb R^m$, $m\ge1$, each standard normal, with cross-covariance $\rho I_m$ for $|\rho|<1$. For fixed $\lambda\in\mathbb R^m$ put $H=\lambda+V$ and

$$
R=\frac{H^\top E}{\|H\|^2}
$$

on $H\ne0$, taking $R=0$ otherwise. There is a constant $c>0$ such that for every $t\ge1$,

$$
\Pr(|R|\ge t)\ge c t^{-m}.
$$

In particular $R$ is neither constant almost surely nor Gaussian. If $\lambda=0$ its law is symmetric about $\rho$; in this case for $m=1$ both the positive and negative parts have infinite expectation.

## Depends on

- [Multivariate normal distribution](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)

## Proof depends on

- Independence of jointly Gaussian blocks with zero cross-covariance (Mathlib, `ProbabilityTheory.HasGaussianLaw.indepFun_of_covariance_eval`).
- [One-dimensional marginal of the standard Gaussian](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/sheppard-formula/map-inner-std-gaussian.md)
- [The standard Gaussian has a density](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-eq-with-density.md)
- [Two-sided Gaussian tail](../../../Probability/high-dimensional-probability/generic-chaining-and-gaussian-processes/gaussian-real-abs-tail.md)
- [The integral from upper level sets](../../../MeasureTheory/integration/layer-cake-formula/integral-from-upper-level-sets.md)

## Expansion

Separate the independent standard normal residual, then integrate first over that residual on $0<\|H\|\le\sqrt{1-\rho^2}/t$. Use the sign of the conditional mean to select a one-sided tail.

## Sources

Derived here. For the weak-instrument setting see Douglas Staiger and James H. Stock, *Instrumental Variables Regression with Weak Instruments*, Econometrica 65(3) (1997), §3, Theorem 1, pp. 560–564.
