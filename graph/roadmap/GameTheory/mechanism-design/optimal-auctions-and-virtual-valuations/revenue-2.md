# Revenue

The product `p * sellQuantile r p`. For a curve `r` that is continuous and concave on `[0, 1]`
with `0 ≤ r 0`, `sellQuantile r p = (valueLaw r).real (Ici p)`, so `revenue r p` equals the
expected posted-price revenue `p * Pr[value ≥ p]` against `valueLaw r`. Without concavity,
`p * sellQuantile r p` can differ from `p * (valueLaw r).real (Ici p)` (see the tests).
