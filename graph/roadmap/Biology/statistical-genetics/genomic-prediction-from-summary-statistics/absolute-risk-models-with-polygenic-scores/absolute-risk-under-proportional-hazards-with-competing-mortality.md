# Absolute risk under proportional hazards with competing mortality

Let $K$ be a nonnegative integer and let $\beta,Z\in\mathbb R^K$ be coefficients and covariates. Take functions $I_0:\mathbb R\to\mathbb R$ and $m:\mathbb R\times\mathbb R^K\to\mathbb R$ and put

$$I(u\mid Z)=I_0(u)\exp\Bigl(\sum_{k=1}^K\beta_kZ_k\Bigr).$$

When $K=0$, the sum is empty and $I=I_0$. For real $a$ and $s$ define

$$R_{a,a+s}(Z)=\int_a^{a+s} I(u\mid Z)\exp\Bigl(-\int_a^u [I(v\mid Z)+m(v\mid Z)]\,dv\Bigr)\,du.$$

Each integral is an oriented interval integral, set to zero when its own integrand is not integrable on that interval. There is no sign or integrability hypothesis in the definition. To interpret it as cumulative disease risk from age $a$ over horizon $s$, use a forward horizon, nonnegative interval-integrable hazards and a first-event model that satisfies the hazard balance equations described in the related result. $I_0$ is the baseline disease hazard and $m$ is the hazard of death from other causes. Ages and horizons use the same unit, and hazards are rates per that unit.

## Related topics

- [Competing-risk absolute risk from cause-specific hazards, with baseline calibration](absolute-risk-eq-integral-and-baseline-c.md): the wanted result links this integral to conditional disease incidence under the cause-specific hazard balance equations and its measurability, integrability and nonzero-conditioning assumptions. It also gives the registry calibration under the at-risk covariate law $F_a$ and bounds the calibration error when another integrable probability law approximates the mean relative risk under $F_a$.
- [Baseline-hazard recovery](../baseline-hazard-eq-div-iff.md): for a probability law $F_a$ of the risk factors at age $a$ under which the relative risk is integrable, its mean relative risk is positive, and a population incidence $\bar I(a)$ equals the mean of $I(a \mid z)$ under $F_a$ if and only if $I_0(a) = \bar I(a) \big/ \int\exp\big(\sum_k\beta_k z_k\big)\,dF_a(z)$.
- [Relative Risk](relative-risk.md)
- [At Risk Covariate Law](at-risk-covariate-law.md)

## Sources

- N. Chatterjee, J. Shi and M. García-Closas, "Developing and evaluating polygenic risk prediction models for stratified disease prevention", *Nature Reviews Genetics* 17 (2016), 392–406, Box 1 ("Incidence-based model for absolute risk of diseases") and section on estimating absolute risk, <https://doi.org/10.1038/nrg.2016.27> (PMC6021129).
