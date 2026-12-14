# Synthetic control

When untreated outcomes follow a linear factor model, a convex combination of control units reproduces the treated unit's covariates and pre-intervention outcomes exactly, and the pre-intervention values of the common factors have a nonsingular second-moment matrix, the error of the synthetic control's counterfactual, in every period, is an explicit linear combination of transitory shocks, free of the unobserved factor loadings.

## Idea

A single treated unit, such as a state that adopts a policy, has no natural control; a weighted average of untreated units chosen to track it before the intervention serves as one. Unlike difference-in-differences, the factor model lets unobserved confounders have time-varying effects; fitting the treated unit's pre-intervention trajectory is meant to make the weights track those confounders too.

## Statements

- [Exact-fit decomposition of the synthetic control error](synthetic-control-exact-fit-decomposition.md)
- [Synthetic control estimator under a linear factor model](synthetic-control-estimator.md): the model and the estimator

## Sources

- A. Abadie, A. Diamond and J. Hainmueller, "Synthetic control methods for comparative case studies: estimating the effect of California's tobacco control program", *Journal of the American Statistical Association* 105(490):493–505, 2010, <https://doi.org/10.1198/jasa.2009.ap08746>, Section 2 and Appendix B (which also bounds the mean of this error as the number of pre-intervention periods grows).
