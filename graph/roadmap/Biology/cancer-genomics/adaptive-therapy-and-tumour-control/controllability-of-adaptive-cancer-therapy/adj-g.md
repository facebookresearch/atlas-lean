# Coupling term `𝒢` of the adjoint phase equation

**Coupling term `𝒢` of the adjoint phase equation** for doses `w₂`, `w₃`, state values `φ`,
`σ`, stress `𝒲`, adjoint values `p`, `q`, `r` and adjoint strain `ℰ(s)`:
`𝒢 = Ψ''(φ) q + (λ_a + w₂) k'(φ) p + q 𝒞ℰ* : ℰ* -`
`λ_p σ p (f'(φ) g(𝒲) + f(φ) g'(𝒲) : 𝒞ℰ*) + h'(φ)(λ_c σ - w₃) r + 𝒞ℰ* : ℰ(s)`, with
`Ψ'' = iteratedDeriv 2 Ψ` and `g'` the tensor derivative (`tensorDeriv`).

## Sources

- H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (4.15).
