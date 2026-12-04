# Naturality of the ordered last-factor splitting

For linear maps `f_j : V_j →ₗ[R] W_j` over a commutative semiring, the ordered splitting
`s_V : (⨂ j : Fin (n + 1), V_j) ≃ₗ[R] (⨂ j : Fin n, V_{j.castSucc}) ⊗[R] V_{last n}`
satisfies `s_W ∘ (⨂ j, f_j) = ((⨂ j : Fin n, f_{j.castSucc}) ⊗ f_{last n}) ∘ s_V`.
