/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-!
# Well-posedness, differentiability and first-order conditions for chemotactic tumour control

Colli, Signori and Sprekels' theorems on the optimal control problem of
`Domains.Biology.CancerGenomics.ChemotacticTumourControl`: the viscous
Cahn–Hilliard–reaction–diffusion tumour system with chemotaxis on a smooth bounded domain
`Ω ⊂ ℝ³` is well posed with strong solutions that stay uniformly inside the interval `(r₋, r₊)`
(Theorem 2.3), the control problem has a minimizer (Theorem 3.1), the control-to-state map is
twice continuously Fréchet differentiable with derivatives given by the linearized and
bilinearized systems (Theorems 4.4, 4.7 and 4.8), these derivatives depend Lipschitz continuously
on the control (Theorems 4.5 and 4.9), the adjoint system is well posed (Theorem 5.2), and every
optimal control satisfies the first-order condition (5.9) (Theorems 5.1 and 5.4).

The control-to-state map is stated with values in `L^∞(Q)³`. The source proves differentiability
into the smaller space `𝒴` of (4.2), which embeds continuously into `L^∞(Q)³`; the statement here
is the image of that result under the embedding. The Lipschitz estimates are stated for the
`L²(Q)³` norm, which the norm of `𝒱` in (2.3) bounds.

## References

* P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control problem in
  a phase field tumor growth model with singular potentials and chemotaxis", arXiv:2009.07574
  (2020; v2 2023), Theorems 2.3, 3.1, 4.4, 4.5, 4.7, 4.8, 4.9, 5.1, 5.2 and 5.4. Published
  version: ESAIM Control Optim. Calc. Var. 27 (2021), paper No. 73,
  <https://doi.org/10.1051/cocv/2021072>.
-/

open MeasureTheory Set

namespace WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted

open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- **Strong well-posedness of the chemotactic tumour system with uniform separation.** Under
`Model.Assumptions` ((W1), (S1)–(S4), (2.33)–(2.34) on a smooth bounded domain `Ω ⊂ ℝ³`), for
every `R` there are `r_* ≤ r^*` in `(r₋, r₊)` and `K` such that every control `u` in
`U_R = {u ∈ L^∞(Q)² | ‖u‖_∞ < R}` has a strong solution `(μ, φ, σ)` of (1.2)–(1.6), unique up to
null sets of `Q`, and every strong solution satisfies `r_* ≤ φ ≤ r^*` on `Q̄` and
`‖μ‖_{L^∞(Q)}, ‖σ‖_{L^∞(Q)} ≤ K`. So the control-to-state map is defined on every `U_R`, in
particular on a neighbourhood of `U_ad`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 2.3, (2.35)–(2.39). -/
public theorem_wanted exists_unique_stateSolution (M : Model) (hM : M.Assumptions) (R : ℝ) :
    ∃ rLow rHigh K : ℝ, rLow ∈ M.interval ∧ rHigh ∈ M.interval ∧
      ∀ u ∈ M.controlBall R,
        (∃ μ φ σ : SpaceTime → ℝ, M.IsStateSolution u μ φ σ) ∧
        (∀ μ φ σ μ' φ' σ' : SpaceTime → ℝ, M.IsStateSolution u μ φ σ →
          M.IsStateSolution u μ' φ' σ' → μ =ᵐ[volume.restrict M.Q] μ' ∧
            φ =ᵐ[volume.restrict M.Q] φ' ∧ σ =ᵐ[volume.restrict M.Q] σ') ∧
        ∀ μ φ σ : SpaceTime → ℝ, M.IsStateSolution u μ φ σ →
          (∀ z ∈ closure M.Q, rLow ≤ φ z ∧ φ z ≤ rHigh) ∧
          eLpNorm μ ⊤ (volume.restrict M.Q) ≤ ENNReal.ofReal K ∧
          eLpNorm σ ⊤ (volume.restrict M.Q) ≤ ENNReal.ofReal K

/-- **Existence of an optimal control for the chemotactic tumour model.** Under
`Model.Assumptions` and (C1)–(C3), there are `ū ∈ U_ad` and a strong solution `(μ̄, φ̄, σ̄)` for
`ū` such that `J(φ̄, ū) ≤ J(φ, u)` for every `u ∈ U_ad` and every strong solution `(μ, φ, σ)`
for `u`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 3.1. -/
public theorem_wanted exists_optimalControl (M : Model) (hM : M.Assumptions) (c : CostData)
    (hc : c.Assumptions M) (B : ControlBox) (hB : B.Assumptions M) :
    ∃ ū ∈ M.admissibleControls B, ∃ μb φb σb : SpaceTime → ℝ, M.IsStateSolution ū μb φb σb ∧
      ∀ u ∈ M.admissibleControls B, ∀ μ φ σ : SpaceTime → ℝ, M.IsStateSolution u μ φ σ →
        M.cost c φb ū ≤ M.cost c φ u

/-- **Twice continuously differentiable control-to-state map of the tumour model.** Under
`Model.Assumptions` there is a map `S : L^∞(Q)² → L^∞(Q)³` such that, for every control `u`, `S u`
is (the class of) a strong solution for `u`; `S` is twice continuously Fréchet differentiable;
for every `ū`, every direction `k` and every strong solution `(μ̄, φ̄, σ̄)` for `ū`, the linearized
system in the direction `k` has a solution and every solution of it represents `DS(ū)[k]`; and
for all directions `h, k` with linearized solutions, the bilinearized system has a solution and
every solution of it represents `D²S(ū)[k][h]`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Lemma 4.1, Theorems 4.4, 4.7
and 4.8 (stated there with values in the space `𝒴` of (4.2), which embeds continuously into
`L^∞(Q)³`). -/
public theorem_wanted exists_controlToState_contDiff (M : Model) (hM : M.Assumptions) :
    ∃ S : Lp ℝ ⊤ (volume.restrict M.Q) × Lp ℝ ⊤ (volume.restrict M.Q) →
        Lp ℝ ⊤ (volume.restrict M.Q) × Lp ℝ ⊤ (volume.restrict M.Q) ×
          Lp ℝ ⊤ (volume.restrict M.Q),
      (∀ u : Lp ℝ ⊤ (volume.restrict M.Q) × Lp ℝ ⊤ (volume.restrict M.Q),
        ∃ μ φ σ : SpaceTime → ℝ, M.IsStateSolution (⇑u.1, ⇑u.2) μ φ σ ∧
        ⇑(S u).1 =ᵐ[volume.restrict M.Q] μ ∧ ⇑(S u).2.1 =ᵐ[volume.restrict M.Q] φ ∧
        ⇑(S u).2.2 =ᵐ[volume.restrict M.Q] σ) ∧
      ContDiff ℝ 2 S ∧
      (∀ ū k : Lp ℝ ⊤ (volume.restrict M.Q) × Lp ℝ ⊤ (volume.restrict M.Q),
        ∀ μb φb σb : SpaceTime → ℝ, M.IsStateSolution (⇑ū.1, ⇑ū.2) μb φb σb →
        (∃ η ξ θ : SpaceTime → ℝ,
          M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑k.1, ⇑k.2) η ξ θ) ∧
        ∀ η ξ θ : SpaceTime → ℝ,
          M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑k.1, ⇑k.2) η ξ θ →
            ⇑(fderiv ℝ S ū k).1 =ᵐ[volume.restrict M.Q] η ∧
            ⇑(fderiv ℝ S ū k).2.1 =ᵐ[volume.restrict M.Q] ξ ∧
            ⇑(fderiv ℝ S ū k).2.2 =ᵐ[volume.restrict M.Q] θ) ∧
      ∀ ū h k : Lp ℝ ⊤ (volume.restrict M.Q) × Lp ℝ ⊤ (volume.restrict M.Q),
        ∀ μb φb σb ηh ξh θh ηk ξk θk : SpaceTime → ℝ,
        M.IsStateSolution (⇑ū.1, ⇑ū.2) μb φb σb →
        M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑h.1, ⇑h.2) ηh ξh θh →
        M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑k.1, ⇑k.2) ηk ξk θk →
        (∃ ν ψ ρ : SpaceTime → ℝ, M.IsBilinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb
          (⇑h.1, ⇑h.2) (⇑k.1, ⇑k.2) ηh ξh θh ηk ξk θk ν ψ ρ) ∧
        ∀ ν ψ ρ : SpaceTime → ℝ, M.IsBilinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb
          (⇑h.1, ⇑h.2) (⇑k.1, ⇑k.2) ηh ξh θh ηk ξk θk ν ψ ρ →
            ⇑(fderiv ℝ (fderiv ℝ S) ū k h).1 =ᵐ[volume.restrict M.Q] ν ∧
            ⇑(fderiv ℝ (fderiv ℝ S) ū k h).2.1 =ᵐ[volume.restrict M.Q] ψ ∧
            ⇑(fderiv ℝ (fderiv ℝ S) ū k h).2.2 =ᵐ[volume.restrict M.Q] ρ

/-- **Lipschitz dependence of the tumour linearized and bilinearized states on the control.**
Under `Model.Assumptions`, for every `R` there is `K` such that for controls `u, u' ∈ U_R` with
strong solutions, directions `h, k ∈ L^∞(Q)²`, linearized solutions `(η, ξ, θ)` at `u` and
`(η', ξ', θ')` at `u'` in the direction `k`, and bilinearized solutions `(ν, ψ, ρ)` at `u` and
`(ν', ψ', ρ')` at `u'` in the directions `h, k`:
`‖(η - η', ξ - ξ', θ - θ')‖_{L²(Q)³} ≤ K ‖u - u'‖_{L²(Q)²} ‖k‖_{L²(Q)²}` and
`‖(ν - ν', ψ - ψ', ρ - ρ')‖_{L²(Q)³} ≤ K ‖u - u'‖_{L²(Q)²} ‖h‖_{L²(Q)²} ‖k‖_{L²(Q)²}`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorems 4.5 and 4.9, (4.65)
and (4.104) (stated there in the norm of the space `𝒱` of (2.3), which bounds the `L²(Q)³`
norm). -/
public theorem_wanted derivatives_lipschitz (M : Model) (hM : M.Assumptions) (R : ℝ) :
    ∃ K : ℝ, ∀ u ∈ M.controlBall R, ∀ u' ∈ M.controlBall R, ∀ h k : Control,
      MemLp h.1 ⊤ (volume.restrict M.Q) → MemLp h.2 ⊤ (volume.restrict M.Q) →
      MemLp k.1 ⊤ (volume.restrict M.Q) → MemLp k.2 ⊤ (volume.restrict M.Q) →
      ∀ μb φb σb μb' φb' σb' : SpaceTime → ℝ, M.IsStateSolution u μb φb σb →
        M.IsStateSolution u' μb' φb' σb' →
      ∀ ηh ξh θh ηk ξk θk ηh' ξh' θh' ηk' ξk' θk' : SpaceTime → ℝ,
        M.IsLinearizedSolution u μb φb σb h ηh ξh θh →
        M.IsLinearizedSolution u μb φb σb k ηk ξk θk →
        M.IsLinearizedSolution u' μb' φb' σb' h ηh' ξh' θh' →
        M.IsLinearizedSolution u' μb' φb' σb' k ηk' ξk' θk' →
        √(∫ z in M.Q, ((ηk z - ηk' z) ^ 2 + (ξk z - ξk' z) ^ 2 + (θk z - θk' z) ^ 2)) ≤
            K * √(M.l2NormSq (u - u')) * √(M.l2NormSq k) ∧
        ∀ ν ψ ρ ν' ψ' ρ' : SpaceTime → ℝ,
          M.IsBilinearizedSolution u μb φb σb h k ηh ξh θh ηk ξk θk ν ψ ρ →
          M.IsBilinearizedSolution u' μb' φb' σb' h k ηh' ξh' θh' ηk' ξk' θk' ν' ψ' ρ' →
          √(∫ z in M.Q, ((ν z - ν' z) ^ 2 + (ψ z - ψ' z) ^ 2 + (ρ z - ρ' z) ^ 2)) ≤
            K * √(M.l2NormSq (u - u')) * √(M.l2NormSq h) * √(M.l2NormSq k)

/-- **Well-posedness of the tumour adjoint system.** Under `Model.Assumptions` and (C1)–(C3), for
every `ū ∈ U_ad` with strong solution `(μ̄, φ̄, σ̄)`, the adjoint system (5.4)–(5.8) has a solution
`(p, q, r)`, unique up to null sets of `Q`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorem 5.2. -/
public theorem_wanted exists_unique_adjointSolution (M : Model) (hM : M.Assumptions)
    (c : CostData) (hc : c.Assumptions M) (B : ControlBox) (hB : B.Assumptions M) (ū : Control)
    (hū : ū ∈ M.admissibleControls B) (μb φb σb : SpaceTime → ℝ)
    (hy : M.IsStateSolution ū μb φb σb) :
    (∃ p q r : SpaceTime → ℝ, M.IsAdjointSolution c ū μb φb σb p q r) ∧
      ∀ p q r p' q' r' : SpaceTime → ℝ, M.IsAdjointSolution c ū μb φb σb p q r →
        M.IsAdjointSolution c ū μb φb σb p' q' r' → p =ᵐ[volume.restrict M.Q] p' ∧
          q =ᵐ[volume.restrict M.Q] q' ∧ r =ᵐ[volume.restrict M.Q] r'

/-- **First-order necessary optimality condition for chemotactic tumour control.** Under
`Model.Assumptions` and (C1)–(C3), if `ū ∈ U_ad` with strong solution `(μ̄, φ̄, σ̄)` minimizes the
cost over `U_ad` and `(p, q, r)` solves the adjoint system, then, with `d = (-𝕙(φ̄) p, r)`,
`∫_Q (d + b₀ ū) · (u - ū) ≥ 0` for every `u ∈ U_ad`. By
`Model.satisfiesFirstOrderCondition_iff`, `ū` is then the projection of `-b₀⁻¹ d` onto `U_ad`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorems 5.1 and 5.4, (5.3) and
(5.9). -/
public theorem_wanted firstOrder_necessary (M : Model) (hM : M.Assumptions) (c : CostData)
    (hc : c.Assumptions M) (B : ControlBox) (hB : B.Assumptions M) (ū : Control)
    (hū : ū ∈ M.admissibleControls B) (μb φb σb : SpaceTime → ℝ)
    (hy : M.IsStateSolution ū μb φb σb)
    (hopt : ∀ u ∈ M.admissibleControls B, ∀ μ φ σ : SpaceTime → ℝ, M.IsStateSolution u μ φ σ →
      M.cost c φb ū ≤ M.cost c φ u)
    (p q r : SpaceTime → ℝ) (hadj : M.IsAdjointSolution c ū μb φb σb p q r) :
    M.SatisfiesFirstOrderCondition c B ū φb p r

end WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted
