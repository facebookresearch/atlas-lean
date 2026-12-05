# Taylor Coeff

The Taylor coefficient at `0` of `f : ℂⁿ → ℂ` at the multi-index `m` of total degree `k`:
the sum of `iteratedFDeriv ℂ k f 0` over all tuples of standard basis vectors whose multi-index
is `m`, divided by `k!`. For a function analytic at `0` this is the coefficient of `zᵐ` in its
power series expansion (`eventually_hasSum_taylorCoeff`).
