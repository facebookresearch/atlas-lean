# Trajectories stay in the state set

Let `K > 0`, let every turnover rate be
nonnegative, `dᵀᵢ ≥ 0`, and let `A` and `Aᴵ` be switching matrices (`IsSwitchingMatrix`). Let
`initialState p ∈ Δ^θ` (`stateSet`), let the dose `D` take values in `[0, D_max]` for almost
every `t ∈ [0, T]`, and let some solution of `Ẋ = F(X, D)` from `initialState p` exist on
`[0, T]` (`IsSolution`). Then the trajectory `X_D^θ` (`trajectory`) solves the same system and
lies in `Δ^θ` at every `t ∈ [0, T]`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Lemma 2.1.
