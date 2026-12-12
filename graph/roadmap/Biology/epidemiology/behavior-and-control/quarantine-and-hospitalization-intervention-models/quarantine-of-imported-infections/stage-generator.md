# Stage Generator

The column generator on the ordered states
`(L₁, L₂, D₁, D₂, U₁, U₂, Rᴰ, Rᵁ, M)`, indexed from zero.
Entry `T i j` is the rate from `j` to `i`. The transitions are `L₁ → L₂` at rate `ε₁`,
`L₂ → D₁` at `p ε₂` and `L₂ → U₁` at `(1 - p) ε₂`, `D₁ → D₂` and `U₁ → U₂` at `γ`, `D₂ → Rᴰ` at
`(1 - δ) γ` and `D₂ → M` at `δ γ`, and `U₂ → Rᵁ` at `γ`. Each diagonal entry of a transient
state is minus its total outflow, and the columns of the absorbing states `Rᴰ, Rᵁ, M` are zero.
Arino et al. (2021) use this matrix for `ε₁, ε₂, γ > 0` and `p, δ ∈ [0, 1]`.

## Sources

- Arino et al. (2021), Appendix A.1 and Appendix B.2.
