# Empirical Coeff

For `m` labelled Boolean vectors `(x_j, y_j)` and a coordinate set `S`, the coefficient is
`m⁻¹ ∑_{j=1}^m σ(y_j) ∏_{i ∈ S} σ(x_{j,i})`, where `σ(true) = 1` and `σ(false) = -1`. It is zero
when `m = 0`.
