# Theta Term add mul Vec

For real vectors `v, w` and a symmetric matrix `τ`, the exponential `Siegel.thetaTerm`, defined
at every real vector, satisfies
`thetaTerm τ (z + τw) v = exp(-iπ ᵗw τ w - 2iπ ᵗw z) · thetaTerm τ z (v + w)`. When `v` and `w`
lie in `ℤ^g`, the two sides are the term of index `v` of the series of `θ(τ, z + τw)` and
`exp(-iπ ᵗw τ w - 2iπ ᵗw z)` times the term of index `v + w` of the series of `θ(τ, z)`.
