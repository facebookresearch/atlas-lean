# Pontryagin minimum principle

**Pontryagin minimum principle** (Parkinson and Roy, Theorem 3.2). Let `Ω ⊆ ℝ²` be a bounded
Lipschitz domain (`IsBoundedLipschitzDomain`), let `T > 0`, let the squared noise intensities
`σsq` be jointly twice continuously differentiable in `(x, w)`, independent of the control value
(`σsq x w = σsq x w'`), with `σⱼ²(x, w) ≥ c` for some `c > 0`, every `x ∈ Ω`, every
`w ∈ controlBox ub` and every `j`, let `ub i ≥ 0` for every `i`, let the intervention cost `ℓ` be
continuous on `controlBox ub`, let the penalties `K` and `G` be measurable with `|K| ≤ C_K` and
`|G| ≤ C_G`, and let `f₀ ∈ L²(Ω)`. Let `U* ∈ admissibleControls T ub M` be a control with
`TV(U*ᵢ) + 2 ub i ≤ M` on `[0, T]` for every `i`, let `f*` be a weak solution of the Fokker–Planck
system for `U*` (`IsStateSolution`) with `J(f*, U*) ≤ J(g, U)` (`cost`) for every
`U ∈ admissibleControls T ub M` and every weak solution `g` for `U`, and let `q` be a weak
solution of the adjoint equation for `U*`, `K` and `G` with fields `Dq`, `D2q`
(`IsAdjointSolution`). Then for almost every `t ∈ (0, T)`,
`H(t, f*(t), q(t), U*(t)) ≤ H(t, f*(t), q(t), w)` (`hamiltonian`) for every `w ∈ controlBox ub`.

## Sources

- C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics", arXiv:2601.20181, Section 3, Theorem 3.2, (19), with the adjoint equation (17) and the Hamiltonian (18).
