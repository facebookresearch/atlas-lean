# Rao Blackwell Variance

An estimate of the conditional variance of `raoBlackwellEstimate` given selection,
`σ² [1 - (A₊ φ(A₊) - A₋ φ(A₋)) / (η² (1 - Φ(A₊) + Φ(A₋)))
+ ((φ(A₊) - φ(A₋)) / (1 - Φ(A₊) + Φ(A₋)))² / η²]`,
unbiased by `rao_blackwell_exposure_unbiased`; it can be negative.
