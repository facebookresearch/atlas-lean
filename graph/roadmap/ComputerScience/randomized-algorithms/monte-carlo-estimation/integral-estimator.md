# The stratified estimator is unbiased

If a real function `f` is integrable under `μ` and
every count `k j` is positive, the stratified estimator has mean `∫ f dμ` under the sampling law:

`∫ S.estimator f k d(S.sampleLaw k) = ∫ f dμ`.

## Sources

- A. B. Owen, *Monte Carlo theory, methods and examples* (2013), Section 8.4, equations (8.6) and (8.7), stated there for a density on a domain, strata of positive probability and `n_j > 0` independent draws from the conditional density of each stratum; derived here for a probability measure `μ` and an integrable `f`, from `integral_eq_sum_cond`.
