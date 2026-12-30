# Theta

The theta function `θ(a, b; z) = ∏_γ [z, z₀; γ a, γ b]` attached to `ρ`, as an unconditional
infinite product in `K`. It is normalized at `z₀` only when `z₀` avoids the orbits of `a` and `b`
(`γ a ≠ z₀` and `γ b ≠ z₀` for every `γ`), which the source's theorems assume and this definition
does not: if `z₀ = γ a` or `z₀ = γ b`, the `γ`-th factor is `0`, the product converges to `0`, and
`theta` is this totalized value, not a theta function. It is the limit of the finite products only
when they converge (`ThetaMultipliable`); otherwise `∏'` returns `1`. `K` carries a Hausdorff
topology, so that this limit is unique (`theta_eq_of_hasProd`). The topology need not be
compatible with the ring operations: a Hausdorff topological field, as in the source, is the
special case. The formula itself does not use `[T2Space K]`; it is kept because a convergent
product can have several limits in a non-Hausdorff space, and only with it is `theta` the limit of
the products (`theta_eq_of_hasProd`).
