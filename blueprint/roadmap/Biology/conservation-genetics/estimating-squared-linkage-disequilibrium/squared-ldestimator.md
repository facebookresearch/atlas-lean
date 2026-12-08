# Squared LDEstimator

Let `c_α` be the coefficients of `squaredLDPolynomial`, indexed by the genotype exponents `α`.
The unphased estimator is `∑_α c_α (∏_s (N_s)_{α_s}) / (n)₄`, where `(m)ᵣ` is the falling
factorial. This estimates `D²` for `n ≥ 4` and `∑_s N_s = n`. The formula is still evaluated when
the counts do not sum to the separately supplied `n`; for `n < 4` it returns zero.
