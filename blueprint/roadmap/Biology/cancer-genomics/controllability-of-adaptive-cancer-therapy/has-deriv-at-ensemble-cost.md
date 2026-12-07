# Gradient of the ensemble cost

**Gradient of the ensemble cost** (Scagliotti et al., Proposition 2.5 and Corollary 2.6). Let
`Θ` be a compact metrizable space with its Borel σ-algebra and `μ` a probability measure on `Θ`.
Let `P : Θ → Params n` be a continuous family (`IsContinuousFamily`) of parameter vectors that are
admissible (`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let
`D_max > 0`, `T > 0`, and let `ℓ` be a nonnegative `C²` penalty. Let `D` be an admissible dose
(`admissibleDoses`), let `δ` be square integrable on `[0, T]`, and for every `θ` let `g^θ` solve
the backward adjoint equation `ġ = -ℓ'(N) 𝟏ᵀ - g ∂ₓF(X, D)`, `g(T) = 0` along the trajectory
`X_D^θ` (`IsAdjoint`, `trajectory`). Then `ε ↦ 𝒥(D + ε δ)` (`ensembleCost`) is differentiable at
`ε = 0` with derivative `∫₀ᵀ ψ(t) δ(t) dt`, where
`ψ(t) = ∫_Θ g^θ(t) F₁^θ(X_D^θ(t)) dμ(θ)` (`switchingFunction`), so that `∇_D 𝒥 = ψ`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Proposition 2.5, Corollary 2.6 and equation (2.23).
