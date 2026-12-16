# Hermite interpolant in Lagrange form

For nodes `y`, a function `f`, derivative values `fp`
at the nodes, and a point `t`, the value
`∑ i, f (y i) * (1 + 2 * ℓᵢ'(y i) * (y i - t)) * ℓᵢ(t)^2 + ∑ i, fp i * (t - y i) * ℓᵢ(t)^2`, where
`ℓᵢ = Lagrange.evalBasis y i`. Levy, *Introduction to Numerical Analysis* (4 January 2021), §3.9.2,
equation (3.50), gives this formula for pairwise distinct nodes with first-derivative data.
