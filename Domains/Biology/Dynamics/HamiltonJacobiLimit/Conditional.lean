/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Assembly
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Measurability

/-!
# The main theorem from the pathwise control

Draft. The conclusion of the Hamilton–Jacobi limit theorem, derived from `PathwiseControl` on
every horizon `T > 0` together with the model hypotheses used for non-explosion, càdlàg paths,
uniqueness and measurability.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Process
open MathlibExt.Analysis.ViscositySolution
open scoped ENNReal NNReal

theorem conclusion_of_pathwiseControl
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ → ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (n₀ : (k : ℕ) → Ω → Population (m k)) (ξ : (k : ℕ) → Ω → Noise (m k))
    (B : ℕ → Ω → ℝ → C(Trait, ℝ)) (β₀ : C(Trait, ℝ))
    (hcoeff : (∃ L : ℝ≥0, LipschitzWith L b) ∧
      (∃ L : ℝ≥0, LipschitzWith L d) ∧ (∃ L : ℝ≥0, LipschitzWith L p))
    (hG : Continuous G ∧ (∀ h, 0 ≤ G h) ∧ (∫ h : ℝ, G h) = 1)
    (hmoments : ∀ a : ℝ, 0 ≤ a → Integrable (fun h => G h * Real.exp (a * |h|)))
    (hinitialMeasurable : ∀ k, Measurable (n₀ k))
    (hnoise : ∀ k, HasLaw (ξ k) (JumpHold.inputMeasure
      (jumpKernel (k + 2) (m k) b d p G)) P)
    (hinterpolation : ∀ k ω t x, B k ω t x = interpolate (m k)
      (fun i => exponent (k + 2)
        (populationPath (k + 2) (m k) b d p G (n₀ k ω) (ξ k ω)
          (t * Real.log (k + 2)) i)) x)
    (hPC : ∀ T : ℝ, 0 < T → Assembly.PathwiseControl P T b d p G β₀ B) :
    (∀ k, ∀ᵐ ω ∂P, Tendsto
      (JumpHold.jumpTime (EventJumpHold.holdRate (eventRate (k + 2) (m k) b d p G))
        (n₀ k ω) (ξ k ω)) atTop atTop) ∧
    ∀ T : ℝ, ∀ hT : 0 < T,
      (∀ k, ∀ᵐ ω ∂P, IsCadlag (fun t : Set.Icc (0 : ℝ) T => B k ω t)) ∧
      ∃ β : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ)),
        IsLimitSolution T hT b d p G β₀ β ∧
        (∀ γ : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ)),
          IsLimitSolution T hT b d p G β₀ γ → γ = β) ∧
        (∀ k ε, NullMeasurableSet {ω | ε ≤ pathEDist T (fun t => B k ω t) β} P) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto
          (fun k => P {ω | ε ≤ pathEDist T (fun t => B k ω t) β}) atTop (𝓝 0)) := by
  refine ⟨Nonexplosion.ae_tendsto_jumpTime_of_hasLaw P m b d p G n₀ ξ hnoise, fun T hT => ?_⟩
  refine ⟨CadlagPath.ae_isCadlag_interpolated P m b d p G n₀ ξ B hnoise hinterpolation T, ?_⟩
  obtain ⟨β, hβ⟩ := Assembly.exists_isLimitSolution hT (hPC T hT)
  refine ⟨β, hβ, fun γ hγ =>
      Uniqueness.isLimitSolution_unique hT b d p G hcoeff hG.2.1 hmoments hβ hγ,
    fun k ε => Measurability.nullMeasurableSet_pathEDist m b d p G n₀ ξ B
      hinitialMeasurable hnoise hinterpolation hT.le β k ε,
    Assembly.tendsto_measure_pathEDist hT (hPC T hT) hcoeff hG.2.1 hmoments hβ⟩

end WantedExt.Biology.HamiltonJacobiLimitWanted
