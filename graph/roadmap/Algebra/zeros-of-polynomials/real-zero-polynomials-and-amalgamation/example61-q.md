# Example61 Q

The second cubic from Sawall–Schweighofer Example 6.1 is `q(x + 1, z)`, where
`q(x, z) = e₃(x₀, …, x₅, z) - z * (x₀*x₃ + x₁*x₄) - x₀*x₁*x₂ - x₃*x₄*x₅`.
Here `e₃` sums all products of three distinct variables. The paper's `xᵢ₊₁` is `X (.inl i)`
for `i : Fin 6`, and `z` is `X (.inr 0)`. Only the shared variables are translated.
