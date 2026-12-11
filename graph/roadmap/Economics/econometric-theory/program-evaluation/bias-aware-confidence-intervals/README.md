# Bias-aware confidence intervals under smoothness classes

When the regression function is known only to lie in a convex smoothness class, such as functions whose Taylor remainder of order $p$ at the cutoff is bounded by $C|x|^p$ on each side, an affine estimator is normal with a variance that does not depend on the function and a bias that ranges over an interval. Subtracting its worst-case bias, rather than an estimate of the bias, gives confidence intervals whose finite-sample coverage is at least the nominal level for every function in the class; and, when the ordered modulus of continuity is attained, one-sided intervals of this form built on the corresponding estimator have the smallest worst-case quantile of excess length.

## Idea

Every function in the class differs from a piecewise polynomial by a remainder bounded by $C|x|^p$, so a linear estimator that is unbiased for piecewise polynomials has worst-case bias $C\sum_i |w(x_i)|\,|x_i|^p$, attained by a remainder that takes the extreme value with the sign of each weight. Because the estimator's spread does not depend on the function, a fixed, worst-case bias correction keeps coverage for every function in the class, while an estimated bias correction cannot. Optimizing over estimators reduces to a bias-variance tradeoff governed by the modulus of continuity, the largest change in the functional compatible with a given distance between the implied means.

## Statements

- [Optimal one-sided confidence intervals for a linear functional over a convex class](optimal-one-sided-confidence-intervals.md)
- [Taylor smoothness classes and linear estimators in a regression-discontinuity model](taylor-smoothness-class-and-linear-rd-estimators.md): the model and the estimators
- [Worst-case bias of a linear estimator over a Taylor class](worst-case-bias-of-linear-rd-estimators.md)
- [Coverage of bias-aware confidence intervals built on a normal estimator with bounded bias](coverage-of-bias-aware-confidence-intervals.md)

## Sources

- T. B. Armstrong and M. Kolesár, "Optimal inference in a class of regression models", *Econometrica* 86(2):655–683, 2018, <https://doi.org/10.3982/ECTA14434>, Sections 2–3.
