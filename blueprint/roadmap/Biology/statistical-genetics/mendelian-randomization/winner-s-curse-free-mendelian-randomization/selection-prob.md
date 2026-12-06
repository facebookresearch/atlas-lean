# Selection Prob

The conditional selection probability `1 - Φ(A₊) + Φ(A₋)` given the exposure
estimate `x`; this is the denominator of the Rao–Blackwellized estimator.
For `λ ≥ 0` this equals the `N(0, η²)` mass of the selection slice
(`rao_blackwell_exposure_unbiased`); for `λ < 0` the two tails overlap and the formula
double-counts.
