# The vector field of a shifted Hill circuit

The vector field on genes `ι` with regulator
sets `R`,
basal production rates `g`, degradation rates `k`, fold changes `lam`, thresholds `x0`
and Hill coefficients `n`:
`dX i = g i * ∏ j ∈ R i, shiftedHill (lam j i) (x0 j i) (n j i) (X j) - k i * X i`.
