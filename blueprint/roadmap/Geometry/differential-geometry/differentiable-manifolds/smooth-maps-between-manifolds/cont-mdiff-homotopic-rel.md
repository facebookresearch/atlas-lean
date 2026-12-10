# Cont MDiff Homotopic Rel

Two maps `f g : M → N` are `Cⁿ`-homotopic relative to `A ⊆ M` if there is a `Cⁿ` map
`H : M × ℝ → N`, for the product model `I.prod 𝓘(ℝ)`, with `H (x, 0) = f x` and `H (x, 1) = g x`
for every `x : M`, and `H (a, t) = f a` for every `a ∈ A` and every `t : ℝ`. By
`Manifold.ContMDiffHomotopicRel.of_contMDiffOn`, for `n ∈ ℕ∞` it is enough to have such a map
that is `Cⁿ` on an open set containing `M × [0, 1]` and fixed on `A × [0, 1]`.
