# First-order optimality system

**First-order optimality system** ((4.1)–(4.2)) for the control `w` with state `X` and adjoint
variables `Y`: there are sign subgradients `λ₂` of `w₂` and `λ₃` of `w₃`
(`IsSignSubgradient`) such that for every admissible `y`,
`0 ≤ ∫_Σ (κ rΓ + γ₁ w₁)(y₁ - w₁) + ∫_0^T (γ₂ w₂ + γ₄ λ₂ - ∫_Ω k(φ) p)(y₂ - w₂) +`
`∫_0^T (γ₃ w₃ + γ₅ λ₃ + ∫_Ω h(φ) r)(y₃ - w₃)`.

## Sources

- H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Theorem 3, (4.1)–(4.2).
