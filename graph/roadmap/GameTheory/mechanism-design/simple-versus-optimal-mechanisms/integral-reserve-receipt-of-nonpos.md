# Integral reserve Receipt of nonpos

If `μ`-almost every bid profile is nonnegative, the integral of `reserveReceipt` at a
nonpositive reserve is the integrated revenue of the eager auction with reserve `0`. Without the
sign condition this fails: for the point mass at the bid profile `(-1, -1)`, the reserve `-1`
collects `-1`, while the reserve `0` sells nothing.
