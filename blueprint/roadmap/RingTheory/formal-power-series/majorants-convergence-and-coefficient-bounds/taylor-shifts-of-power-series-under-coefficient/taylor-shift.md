# Taylor shift of a power series

Let `L` be a complete nontrivially normed field with an
ultrametric absolute value, `a ∈ L` and `F ∈ L⟦X⟧`. The Taylor shift of `F` by `a` is the power
series whose coefficient of `X ^ n` is the sum `∑' k, coeff (n + k) F * (n + k).choose n * a ^ k`,
with the convention that a sum that is not summable is `0`. For when these sums converge, see
`PowerSeries.summable_taylorShift_coeff`.
