# Hermite interpolant in Lagrange form

For nodes `y`, a function `f`, derivative values `fp`
at the nodes, and a point `t`, the value `∑ i, f (y i) * (1 + 2 * ℓᵢ'(y i) * (y i - t)) * ℓᵢ(t)^2
+ ∑ i, fp i * (t - y i) * ℓᵢ(t)^2`, where `ℓᵢ = Lagrange.evalBasis y i`. When `fp i` is the
interval derivative of `f` at `y i`, this is the degree-`2n+1` Hermite interpolant of `f`
(Levy (3.50)).
