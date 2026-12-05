# Is Protocell Solution

Weak measure-valued solution of the fast–slow protocell PDE
`∂f/∂t = ∂/∂x[s x (1 - x) f] + λ f [G_FS - ⟨G_FS⟩]` with initial measure `μ₀`.
Each `μ t` for `t ≥ 0` is a probability measure supported on `[0, 1]`, `μ 0 = μ₀`,
and for every `C¹` test function `φ` the pairing `t ↦ ∫ φ dμ t` has, at each `t ≥ 0`,
the one-sided derivative within `Set.Ici 0` given by
`∫ (-s x (1 - x) φ'(x) + λ (G_FS(x) - ⟨G_FS⟩_{μ t}) φ(x)) dμ t`
(the flux coefficient `s x (1 - x)` vanishes at both endpoints, so no boundary terms
appear). The one-sided derivative keeps the condition at `t = 0` to forward times.
