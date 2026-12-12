# Rescaling one gene changes only its own adjustment

Replacing the expression values of
one gene `g₀` by `a * Y g₀ s + b` with `a > 0` leaves the adjusted data of every other gene
unchanged and transforms those of `g₀` in the same way. The standardized data of `g₀` do not
change, and all the other estimates of `adjust` depend on the data only through the
standardized data. The design is assumed identifiable, as in `leastSquares_standardization`.
