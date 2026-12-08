# Bang-bang structure of optimal doses

**Bang-bang structure of optimal doses** (Scagliotti et al., Remark 4, with `ψ = ∇𝒥` as in
Proposition 2.5). Let `Θ` be a compact metrizable space with its Borel σ-algebra and `μ` a
probability measure on `Θ`. Let `P : Θ → Params n` be a continuous family
(`IsContinuousFamily`) of parameter vectors that are admissible (`Params.IsAdmissible`) for
bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let `D_max > 0`, `T > 0`, and let `ℓ` be a
nonnegative `C²` penalty. Let `D⋆` be an admissible dose (`admissibleDoses`) minimising the
averaged ensemble cost `𝒥` (`ensembleCost`) over the admissible doses, and for every `θ` let
`g^θ` solve the backward adjoint equation along `X_{D⋆}^θ` (`IsAdjoint`, `trajectory`). Write
`ψ(t) = ∫_Θ g^θ(t) F₁^θ(X_{D⋆}^θ(t)) dμ(θ)` (`switchingFunction`). Then for almost every
`t ∈ [0, T]`, `D⋆(t)` minimises `ψ(t) v` over `v ∈ [0, D_max]`; in particular `D⋆(t) = 0` if
`ψ(t) > 0` and `D⋆(t) = D_max` if `ψ(t) < 0`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Remark 4, Proposition 2.5 and Corollary 2.6.
