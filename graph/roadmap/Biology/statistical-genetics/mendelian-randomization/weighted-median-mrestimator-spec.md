# Midpoint percentiles and interpolant of the weighted median Mendelian randomization estimator

**Midpoint percentiles and interpolant of the weighted median Mendelian randomization
estimator.** For `J = n + 1 ≥ 1` variants, let `σ` be a fixed ordering of their ratio
estimates, allowing any fixed order among ties. With positive normalized weights, the midpoint
percentiles bracket `1/2` and are strictly increasing. The interpolant is continuous on the
interval between the endpoint percentiles, passes through each ordered ratio estimate, and is
linear on every adjacent-knot interval. The weighted median estimator is its value at `1/2`;
equal weights recover the simple median MR estimator, including both odd and even numbers of
variants.

The nonzero exposure hypothesis ensures genuine ratios rather than the value 0 that a zero
denominator gives. Weights are otherwise arbitrary; `normalizedIVWWeight bX se` is the choice
Bowden et al. suggest when the outcome standard errors are positive. The case `n = 0` has a
singleton interpolation interval and the estimator is the sole ratio estimate.

## Sources

- J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator", Genetic Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965.
