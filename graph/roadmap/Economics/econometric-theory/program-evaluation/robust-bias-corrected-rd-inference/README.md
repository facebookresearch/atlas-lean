# Robust bias-corrected inference in regression-discontinuity designs

When the main and pilot bandwidths are equal, the local-linear sharp regression-discontinuity estimator corrected by local-quadratic estimates of its leading bias is exactly the local-quadratic estimator, so robust bias correction amounts to fitting one order higher while keeping the variability of the higher-order fit in the standard error. The source's asymptotic normality of the robust bias-corrected t-statistic over a range of bandwidths is not stated here.

## Idea

The local-linear estimator of the jump at the cutoff has a first-order bias proportional to the second derivatives of the regression functions whenever the bandwidth shrinks at the mean-squared-error-optimal rate. Subtracting an estimate of that bias recenters the statistic, but the estimate adds variability that the conventional standard error ignores unless the pilot bandwidth is much larger than the main one. The source rescales by the full conditional variance of the bias-corrected estimator; when the two bandwidths are equal, the bias-corrected local-linear estimator is exactly the local-quadratic estimator.

## Statements

- [With equal bandwidths, bias correction by one order higher is the higher-order local polynomial estimator](equal-bandwidth-bias-correction-is-higher-order-fit.md)
- [Local polynomial estimators at a regression-discontinuity cutoff](local-polynomial-rd-estimators.md): the estimators and bias constants

## Sources

- S. Calonico, M. D. Cattaneo and R. Titiunik, "Robust nonparametric confidence intervals for regression-discontinuity designs", *Econometrica* 82(6):2295–2326, 2014, <https://doi.org/10.3982/ECTA11757>, Sections 2–2.1 and Appendix A.
