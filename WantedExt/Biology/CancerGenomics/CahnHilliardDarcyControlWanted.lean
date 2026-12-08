/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardDarcy
public import Domains.Biology.CancerGenomics.CahnHilliardDarcyControl

/-!
# Optimal distributed control of the Cahn–Hilliard–Darcy tumour model

The well-posedness of the Cahn–Hilliard–Darcy system with mass sources, unmatched viscosity and
singular potential in two dimensions, the continuous dependence of its strong solutions on the
control, and the existence of an optimal distributed control together with its first-order
necessary and second-order sufficient optimality conditions, for the model of
`Domains.Biology.CancerGenomics.CahnHilliardDarcy` and the control problem of
`Domains.Biology.CancerGenomics.CahnHilliardDarcyControl`.

## References

* M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, "Optimal distributed control for a
  Cahn-Hilliard-Darcy system with mass sources, unmatched viscosities and singular potential",
  arXiv:2308.01569v3 (2024), <https://arxiv.org/abs/2308.01569>: Theorem 3.1, Proposition 3.2,
  Proposition 3.3, Theorem 4.1, Theorems 5.1–5.2 with Proposition 5.2, Proposition 6.2 and
  Theorem 6.1. Published version: ESAIM Control Optim. Calc. Var. 30 (2024), 52,
  <https://doi.org/10.1051/cocv/2024041>.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.CahnHilliardDarcyControlWanted

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open Domains.Biology.CancerGenomics.CahnHilliardDarcy
open Domains.Biology.CancerGenomics.CahnHilliardDarcyControl

/-- **Optimal distributed control of the Cahn–Hilliard–Darcy tumour model.** Let `Ω ⊆ ℝ²` be a
bounded domain with smooth boundary (`SmoothDomain`), `T > 0`, `Q = (0, T) × Ω`, let the singular
part `F` of the potential `Ψ(s) = F(s) - Θ₀ s²/2` satisfy (A1) and (A1)′ with constants
`0 < Θ < Θ₀` (`IsSingularPotential`), and let the viscosity satisfy `ν ∈ C³(ℝ)`,
`0 < ν_* ≤ ν ≤ ν^*` and `|ν'|, |ν''|, |ν'''| ≤ ν^*` (`IsViscosity`). For a mass source `S`
satisfying (A3) (`Model.IsSource`: `S ∈ L²(0, T; H¹(Ω)) ∩ H¹(0, T; L²(Ω))` with zero spatial mean)
and an initial datum `φ₀ ∈ H²_N(Ω)` with `φ̄₀ ∈ (-1, 1)`, `|φ₀| < 1` almost everywhere and
`-Δφ₀ + F'(φ₀) ∈ H¹(Ω)` (`Model.IsInitialDatum`):

1. **State system.** For every control `R ∈ 𝒰 = L²(0, T; H¹(Ω)) ∩ H¹(0, T; (H¹(Ω))')`
   (`controlSpace`, with the time derivative measured by `dualTimeDerivNorm`) satisfying the mean
   constraint
   `|φ̄₀ + ∫₀ᵗ R̄(τ) dτ| ≤ 1 - δ₀` on `[0, T]` for some `δ₀ ∈ (0, 1)` (`Model.MeanConstraint`), the
   system `ν(φ) u = -∇P + μ ∇φ`, `div u = S`, `φₜ + div(φ u) = Δμ + S + R`,
   `μ = -Δφ + Ψ'(φ)`, `u · n = ∂ₙ μ = ∂ₙ φ = 0` on `∂Ω`, `φ(0) = φ₀`, has a strong solution
   `(u, P, φ, μ)` with `φ ∈ C([0, T]; H³(Ω)) ∩ L²(0, T; H⁵(Ω)) ∩ H¹(0, T; H¹(Ω))` and the
   regularity of `Model.IsStrongSolution`; it is unique (`Model.StateEq`: two strong solutions
   agree almost everywhere), and it is strictly separated from the pure phases: for some
   `δ₁ ∈ (0, 1)`, `|φ(t, x)| ≤ 1 - δ₁` for almost every `x ∈ Ω`, for every `t ∈ [0, T]`.
   **Continuous dependence (3.8).** For every `δ₀ ∈ (0, 1)` and every bound `K` there is
   `C > 0` such that strong solutions `s₁, s₂` with the same `φ₀` and `S` and controls
   `R₁, R₂ ∈ 𝒰` satisfying the mean constraint with `δ₀`, with `‖φ₀‖_{H²(Ω)}`,
   `‖-Δφ₀ + F'(φ₀)‖_{H¹(Ω)}` (`Model.InitialBound`), `‖S‖_{L²(0,T;H¹(Ω)) ∩ H¹(0,T;L²(Ω))}`
   (`Model.sourceNorm`) and `‖Rᵢ‖_𝒰` (`controlNorm`) at most `K`, satisfy, for every
   `t ∈ (0, T]`,
   `‖φ₁ - φ₂‖_{H¹(0,t;L²(Ω)) ∩ C([0,t];H²(Ω)) ∩ L²(0,t;H⁴(Ω))} + ‖μ₁ - μ₂‖_{L²(0,t;H²(Ω))}
     + ‖u₁ - u₂‖_{L²(0,t;L⁴(Ω))} + ‖P₁ - P₂‖_{L²(0,t;W^{2,4/3}(Ω))}
     ≤ C ‖R₁ - R₂‖_{L²(0,t;L²(Ω))}` (`Model.stateDiffNorm`).
   The constant depends only on `K`, `δ₀` and the structural data `Ω`, `T`, `F`, `Θ₀`, `ν`; the
   source lists the dependence on the norms bounded by `K`, `Ω` and `T`, and `δ₀` enters through
   the separation property. By `meanConstraint_of_mem_enlarged`, every control of the enlarged
   set `𝒰̃` (`enlargedControls`) satisfies the mean constraint with `δ₀`, so these statements
   apply to every control of `𝒰̃`, as in the source's Proposition 3.3.

For targets `φ_Ω ∈ H¹(Ω)` and `φ_Q ∈ L²(Q)`, weights `α₁, α₂, β ≥ 0` not all zero, a radius
`r₁ > 0`, a margin `δ₀ ∈ (0, (1 - |φ̄₀|)/2)`, bounds `R_min ≤ R_max` almost everywhere in `L^∞(Q)`,
and a nonempty admissible set
`𝒰_ad = {R ∈ 𝒰 ∩ L^∞(Q) | ‖R‖_𝒰 ≤ r₁, ‖R‖_{L¹(Q)} ≤ (1 - 2δ₀ - |φ̄₀|) |Ω|, R_min ≤ R ≤ R_max}`
(`admissibleControls`), consider the minimization of
`J(φ, R) = α₁/2 ‖φ(T) - φ_Ω‖²_{L²(Ω)} + α₂/2 ‖φ - φ_Q‖²_{L²(Q)} + β/2 ‖R‖²_{L²(Q)}`
(`cost`) over `R ∈ 𝒰_ad`, `φ` the phase field of the strong solution for `R`:

2. **Existence.** There is a globally optimal control `R* ∈ 𝒰_ad`: with a strong solution `s*`
   for `R*`, `J(φ*, R*) ≤ J(φ, R)` for every `R ∈ 𝒰_ad` and every strong solution for `R`.
3. **First-order conditions.** If `R*` is locally optimal (`IsLocallyOptimal`, in the norm
   of `𝒰`) with strong solution `s* = (u*, P*, φ*, μ*)`, then the backward adjoint system
   `ν(φ*) w = ∇π - ρ ∇φ*`, `div w = 0`, `ζ = Δρ + w · ∇φ*`,
   `-∂ₜρ - u* · ∇ρ + Δζ - Ψ''(φ*) ζ + w · ∇μ* + ν'(φ*) u* · w = α₂ (φ* - φ_Q)`,
   `∂ₙ ρ = ∂ₙ ζ = w · n = 0` on `∂Ω`, `ρ(T) = α₁ (φ*(T) - φ_Ω)`, with `π` the zero-mean solution
   of `Δπ = div(ρ ∇φ*) + ν'(φ*) ∇φ* · w`, `∂ₙ π = 0`, has a weak solution `(w, π, ρ, ζ)`
   (`Model.IsAdjointState`), and every such adjoint state satisfies the variational inequality
   `∫_Q (ρ + β R*)(R - R*) dx dt ≥ 0` for all `R ∈ 𝒰_ad`.
4. **Second-order sufficiency.** Suppose `β > 0` and `R* ∈ 𝒰_ad`, with strong solution `s*` and
   adjoint state `(w*, π*, ρ*, ζ*)`, satisfies the variational inequality, and that for every
   `h` in the critical cone `C(R*)` (`criticalCone`) that is not zero almost everywhere in
   `Q`, the derivative `ρ̃_h` at `R*` in the direction `h` of the control-to-costate map exists
   (`HasCostateDirDeriv`) and `Ĵ''(R*)[h, h] = ∫_Q (β h + ρ̃_h) h dx dt > 0`. Then there are
   `λ, θ > 0` with `J(φ, R) ≥ J(φ*, R*) + θ ‖R - R*‖²_{L²(Q)}` for every `R ∈ 𝒰_ad` with
   `‖R - R*‖_{L²(Q)} < λ` and every strong solution for `R`: `R*` is a strict local minimizer of
   the reduced cost on `𝒰_ad`.

Source: M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3, Theorem 3.1,
Proposition 3.2 (estimate (3.8)), Proposition 3.3, Theorem 4.1, Theorem 5.2 (with Proposition
5.2) and Theorem 6.1 (with Proposition 6.2 and Definition 6.2). -/
public theorem_wanted optimalDistributedControl (M : Model) (hT : 0 < M.T) {Θ : ℝ}
    (hF : IsSingularPotential M.F Θ M.Θ₀) {νlo νhi : ℝ} (hν : IsViscosity M.ν νlo νhi) :
    -- 1. existence, uniqueness and strict separation of strong solutions
    (∀ (S R : ℝ → E 2 → ℝ) (φ₀ : E 2 → ℝ) (δ₀ : ℝ), M.IsSource S → M.IsInitialDatum φ₀ →
      δ₀ ∈ Ioo (0 : ℝ) 1 → R ∈ controlSpace M → M.MeanConstraint φ₀ R δ₀ →
      (∃ s : State, M.IsStrongSolution S R φ₀ s) ∧
      (∀ s s' : State, M.IsStrongSolution S R φ₀ s → M.IsStrongSolution S R φ₀ s' →
        M.StateEq s s') ∧
      ∀ s : State, M.IsStrongSolution S R φ₀ s → ∃ δ₁ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc 0 M.T,
        ∀ᵐ x ∂volume.restrict M.Ω.carrier, |s.φ t x| ≤ 1 - δ₁) ∧
    -- 1. continuous dependence on the control, (3.8)
    (∀ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (S R₁ R₂ : ℝ → E 2 → ℝ) (φ₀ : E 2 → ℝ) (s₁ s₂ : State),
        M.IsSource S → M.sourceNorm S ≤ ENNReal.ofReal K →
        M.IsInitialDatum φ₀ → M.InitialBound φ₀ K →
        R₁ ∈ controlSpace M → R₂ ∈ controlSpace M →
        controlNorm M R₁ ≤ ENNReal.ofReal K → controlNorm M R₂ ≤ ENNReal.ofReal K →
        M.MeanConstraint φ₀ R₁ δ₀ → M.MeanConstraint φ₀ R₂ δ₀ →
        M.IsStrongSolution S R₁ φ₀ s₁ → M.IsStrongSolution S R₂ φ₀ s₂ →
        ∀ t ∈ Ioc 0 M.T, M.stateDiffNorm t s₁ s₂ ≤
          ENNReal.ofReal C *
            eLpNorm (Function.uncurry (R₁ - R₂)) 2 (volume.restrict (cylinder t M.Ω.carrier))) ∧
    -- 2.–4. the optimal control problem
    ∀ (S : ℝ → E 2 → ℝ) (φ₀ φΩ : E 2 → ℝ) (φQ : ℝ → E 2 → ℝ) (α₁ α₂ β r₁ δ₀ : ℝ)
      (Rmin Rmax : ℝ → E 2 → ℝ),
      M.IsSource S → M.IsInitialDatum φ₀ → MemSobolevOn 1 2 M.Ω.carrier φΩ →
      MemLp (Function.uncurry φQ) 2 (volume.restrict M.Q) →
      0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ β → (α₁ ≠ 0 ∨ α₂ ≠ 0 ∨ β ≠ 0) → 0 < r₁ →
      0 < δ₀ → δ₀ < (1 - |spatialMean M.Ω.carrier φ₀|) / 2 →
      MemLp (Function.uncurry Rmin) ⊤ (volume.restrict M.Q) →
      MemLp (Function.uncurry Rmax) ⊤ (volume.restrict M.Q) →
      (∀ᵐ q ∂volume.restrict M.Q, Rmin q.1 q.2 ≤ Rmax q.1 q.2) →
      (admissibleControls M φ₀ r₁ δ₀ Rmin Rmax).Nonempty →
      -- 2. existence of a globally optimal control
      (∃ Rs ∈ admissibleControls M φ₀ r₁ δ₀ Rmin Rmax, ∃ ss : State,
        M.IsStrongSolution S Rs φ₀ ss ∧
        ∀ R ∈ admissibleControls M φ₀ r₁ δ₀ Rmin Rmax, ∀ s : State,
          M.IsStrongSolution S R φ₀ s →
            cost M α₁ α₂ β φΩ φQ ss.φ Rs ≤ cost M α₁ α₂ β φΩ φQ s.φ R) ∧
      -- 3. first-order necessary conditions
      (∀ (Rs : ℝ → E 2 → ℝ) (ss : State),
        IsLocallyOptimal M S φ₀ α₁ α₂ β φΩ φQ (admissibleControls M φ₀ r₁ δ₀ Rmin Rmax) Rs →
        M.IsStrongSolution S Rs φ₀ ss →
        (∃ a : Adjoint, M.IsAdjointState α₁ α₂ φΩ φQ ss a) ∧
        ∀ a : Adjoint, M.IsAdjointState α₁ α₂ φΩ φQ ss a →
          ∀ R ∈ admissibleControls M φ₀ r₁ δ₀ Rmin Rmax,
            0 ≤ ∫ q in M.Q, (a.ρ q.1 q.2 + β * Rs q.1 q.2) * (R q.1 q.2 - Rs q.1 q.2)) ∧
      -- 4. second-order sufficient condition
      (0 < β → ∀ Rs ∈ admissibleControls M φ₀ r₁ δ₀ Rmin Rmax, ∀ (ss : State) (a : Adjoint),
        M.IsStrongSolution S Rs φ₀ ss → M.IsAdjointState α₁ α₂ φΩ φQ ss a →
        (∀ R ∈ admissibleControls M φ₀ r₁ δ₀ Rmin Rmax,
          0 ≤ ∫ q in M.Q, (a.ρ q.1 q.2 + β * Rs q.1 q.2) * (R q.1 q.2 - Rs q.1 q.2)) →
        (∀ h ∈ criticalCone M β Rmin Rmax Rs a.ρ,
          ¬ Function.uncurry h =ᵐ[volume.restrict M.Q] 0 →
          ∃ ρ' : ℝ → E 2 → ℝ, HasCostateDirDeriv M S φ₀ α₁ α₂ φΩ φQ Rs h ρ' ∧
            0 < ∫ q in M.Q, (β * h q.1 q.2 + ρ' q.1 q.2) * h q.1 q.2) →
        ∃ lam θ : ℝ, 0 < lam ∧ 0 < θ ∧ ∀ R ∈ admissibleControls M φ₀ r₁ δ₀ Rmin Rmax,
          eLpNorm (Function.uncurry (R - Rs)) 2 (volume.restrict M.Q) < ENNReal.ofReal lam →
          ∀ s : State, M.IsStrongSolution S R φ₀ s →
            cost M α₁ α₂ β φΩ φQ ss.φ Rs +
                θ * (eLpNorm (Function.uncurry (R - Rs)) 2 (volume.restrict M.Q)).toReal ^ 2 ≤
              cost M α₁ α₂ β φΩ φQ s.φ R)

end WantedExt.Biology.CancerGenomics.CahnHilliardDarcyControlWanted
