# Invariance of the state set

**Invariance of the state set** (Scagliotti et al., Lemma 2.1). Let `K > 0`, let every
turnover rate be nonnegative, `dᵀᵢ ≥ 0`, and let the switching matrices `A` and `Aᴵ` have
nonnegative off-diagonal entries and columns summing to zero (`IsSwitchingMatrix`). Let the dose
`D` take values in `[0, D_max]` for almost every `t ∈ [0, T]`, and let `X` solve
`Ẋ = F(X, D)`, `X(0) = x₀` on `[0, T]` (`IsSolution`) with `x₀ ∈ Δ^θ` (`stateSet`). Then
`X(t) ∈ Δ^θ`, that is `Xᵢ(t) ≥ 0` for every clone and `∑ᵢ Xᵢ(t) ≤ K`, for every `t ∈ [0, T]`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Lemma 2.1 and its proof in Appendix A.
