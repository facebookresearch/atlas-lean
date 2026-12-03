# Twist by a Dirichlet character

For a Dirichlet character `χ` modulo `D`, the function
`g(χ̄)⁻¹ ∑_{u mod D} χ̄(u) f|_k [[1, u/D], [0, 1]]`, with `g(χ̄)` the Gauss sum of `χ̄ = χ⁻¹` for
the standard additive character. For primitive `χ` it is the twist `f ⊗ χ` of `f` by `χ`, with
coefficients `χ(n) a_n(f)` (`CuspForm.twistFun_properties`). For imprimitive `χ` the Gauss sum
can vanish, and then, as `0⁻¹ = 0`, the function is `0`: for the trivial character `χ₀` modulo
`4`, `twistFun 12 Δ χ₀ = 0`.
