# The transformation law of the Weierstrass function at `N`-torsion points

For `N ≥ 1`,
any label `v : Fin 2 → ZMod N` (`v = 0` allowed), `γ = !![a, b; c, d] ∈ SL₂(ℤ)` and `τ` in the
upper half-plane, `weierstrassTorsion N v (γ • τ) = (cτ + d) ^ 2 * weierstrassTorsion N (v γ) τ`,
where `v γ = labelVecMul N v γ` is the row vector `v` times the reduction of `γ` modulo `N`.
