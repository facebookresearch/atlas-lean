# Forward sensitivities

For a map `θ` (read `θ (t, z)` as the state-and-fraction pair at
time `t` of the solution started from `z`), an initial state `x₀`, a PrEP fraction `e` and a time
`t`, the first component of the derivative of `z ↦ θ (t, z)` at `(x₀, e)` in the direction
`(0, 1)`. For parameters `P` and a group `k`, under the hypotheses of `spillover_equations`
(among them `P.delta j = 0` for every `j`, `θ` a family of integral curves of `augField P k`
on a time interval `J` with `θ (0, z) = z`, and `e = P.prep k`), for `t ∈ J` it is the derivative
in `e` of the state at time `t`: its entries are `σ_j = ∂S_j/∂ε_k` at `Sum.inr j` and
`γ_j = ∂I_j/∂ε_k` at `Sum.inl j`, where `ε_k` is the PrEP fraction of group `k`.
