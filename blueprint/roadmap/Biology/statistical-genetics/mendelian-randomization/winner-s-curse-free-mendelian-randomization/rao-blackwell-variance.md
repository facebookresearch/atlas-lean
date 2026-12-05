# Rao Blackwell Variance

The plug-in variance of the Rao–Blackwellized exposure estimate,
`σ² [1 - (A₊ φ(A₊) - A₋ φ(A₋)) / (η² (1 - Φ(A₊) + Φ(A₋)))
+ ((φ(A₊) - φ(A₋)) / (1 - Φ(A₊) + Φ(A₋)))² / η²]`.
Its conditional expectation given selection is the conditional variance of
`raoBlackwellEstimate` (see the theorem).
