# Multispecies mass balance

Multispecies mass balance on a one-dimensional box `[a, b]`, at time `t`. Suppose that at
every `x` between `a` and `b` each concentration `c_i(·, x)` has time derivative
`(S *ᵥ r(c))_i - ∂ₓ J_i` at `t` and each flux `J_i(t, ·)` has derivative `∂ₓ J_i(t, x)` at `x`,
that `∑ i, l i * S i j = 0` for every reaction `j`, and that `x ↦ ∂ₜ c_i(t, x)` and
`x ↦ ∂ₓ J_i(t, x)` are interval integrable between `a` and `b`. Then the conserved inventory
`t ↦ ∫ x in a..b, l ⬝ᵥ c t x` has derivative `-(l ⬝ᵥ J(t, b) - l ⬝ᵥ J(t, a))` at `t`: it changes
only by the net boundary flux. It also assumes `hswap`, differentiation under the integral sign
per species (each `t ↦ ∫ x in a..b, c t x i` has derivative `∫ x in a..b, ∂ₜ c t x i` at `t`),
and `hc_all`, interval integrability of every species concentration between `a` and `b` at every
time `t'`. Without `a ≤ b` this is a signed identity for the oriented integral; the inventory
interpretation requires `a ≤ b`.
