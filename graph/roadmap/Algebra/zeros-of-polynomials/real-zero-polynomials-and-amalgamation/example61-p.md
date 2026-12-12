# Example61 P

The first cubic from Sawall–Schweighofer Example 6.1 is `p(x + 1, y)`, where
`p(x, y) = e₃(x₀, …, x₅, y) - y * (x₀*x₃ + x₁*x₄ + x₂*x₅) - x₀*x₁*x₂ - x₃*x₄*x₅`.
Here `e₃` sums all products of three distinct variables. The paper's `xᵢ₊₁` is `X (.inl i)`
for `i : Fin 6`, and `y` is `X (.inr 0)`. Only the shared variables are translated.
