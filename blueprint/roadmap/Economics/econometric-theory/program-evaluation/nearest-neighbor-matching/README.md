# Nearest-neighbor matching estimators

With a fixed number $M$ of matches, matching with replacement imputes each unit's missing potential outcome by the average outcome of the $M$ nearest units, in covariate distance, with the opposite treatment (each arm having at least $M$ units and covariate distances having no ties); the resulting estimator of the average treatment effect is a weighted difference of observed outcomes, with weights given by the number of times each unit is used as a match, and, for integrable potential outcomes, its error splits into a covariate term, a noise term and a conditional bias from inexact matches.

## Idea

Each unit's own outcome is used once for itself and once for every unit that uses it as a match, which is why the estimator weights each outcome by $1 + K_M(i)/M$. When matches are exact the conditional bias vanishes; in general it depends on how far the matched covariates are from the unit's own, and the source studies its stochastic order in terms of the covariate dimension and the large-sample variance of the estimator; those results are stated here as nodes still to expand, while the conditional variance and the efficiency comparison are proved.

## Statements

- [Nearest-neighbor matching estimator of the average treatment effect](matching-estimator.md)
- [Mean and variance of the matching estimator given covariates and treatments](conditional-mean-and-variance-of-the-matching-estimator.md)
- [Bias order, consistency and asymptotic normality of matching estimators](asymptotic-properties-of-matching-estimators.md)
- [The efficiency loss of matching with M matches is less than 1/(2M)](efficiency-loss-of-matching-with-a-scalar-covariate.md)

## Sources

- A. Abadie and G. W. Imbens, "Large sample properties of matching estimators for average treatment effects", *Econometrica* 74(1):235–267, 2006, <https://doi.org/10.1111/j.1468-0262.2006.00655.x>, Sections 2–3.
