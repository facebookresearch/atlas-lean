/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Riesz representation and doubly robust population moments -/

@[expose] public section

namespace WantedExt.Biology.RieszRepresenterWanted

open MeasureTheory
open scoped ENNReal

/-- An ambient square-integrable representer of the expected functional on `Γ`. -/
def Represents {X : Type*} [MeasurableSpace X] (pr : Measure X)
    (Γ : Submodule ℝ (Lp ℝ 2 pr)) (m : Γ → X → ℝ) (α : Lp ℝ 2 pr) : Prop :=
  ∀ γ : Γ, (∫ w, m γ w ∂pr) = ∫ w, α w * (γ : Lp ℝ 2 pr) w ∂pr

/-- A linear, mean-square continuous expected functional on a possibly nonclosed nuisance
subspace has a unique minimal Riesz representer in its closure. Every ambient representer
projects to this one, whose norm is the operator norm of the functional and is at most
`√Qbar`. Under residual orthogonality, the population moment equals the target when either
the regression or the minimal representer is correct, and all displayed moments are integrable.

The outcome, which is square integrable, and the covariates, whose law is `pr`, share a
probability space; the outcome need not be a function of
the covariates. Linearity concerns only the expectation of `m`. The nonnegative finite
continuity constant and positive exponent bound the extended integral of the square, with
almost-everywhere strong measurability explicit, so square integrability is a conclusion.
Residual orthogonality expresses the regression/projection condition without assuming that
projection onto a nonclosed subspace exists. `F` is the continuous extension to the closure;
its restriction has the original functional's operator norm. Riesz representation uses
`InnerProductSpace.toDual`.

Source: V. Chernozhukov, W. K. Newey and R. Singh, "A simple and general debiased machine
learning theorem with finite-sample guarantees", Biometrika 110 (2023), 257–264,
Section 3, Assumption 1, Lemma 1 and the following doubly robust estimating equation,
https://doi.org/10.1093/biomet/asac033. -/
public theorem_wanted exists_minimalRepresenter_and_doublyRobustMoment
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (pr : Measure X) [IsProbabilityMeasure pr]
    (W : Ω → X) (hW : MeasurePreserving W P pr)
    (Y : Ω → ℝ) (hY : MemLp Y 2 P)
    (Γ : Submodule ℝ (Lp ℝ 2 pr)) (γ₀ : Γ) (m : Γ → X → ℝ)
    (θ₀ : ℝ) (hθ₀ : θ₀ = ∫ w, m γ₀ w ∂pr)
    (hadd : ∀ γ δ : Γ, (∫ w, m (γ + δ) w ∂pr) =
      (∫ w, m γ w ∂pr) + ∫ w, m δ w ∂pr)
    (hsmul : ∀ (c : ℝ) (γ : Γ), (∫ w, m (c • γ) w ∂pr) =
      c * ∫ w, m γ w ∂pr)
    (Qbar q : ℝ) (hQbar : 0 ≤ Qbar) (hq : 0 < q)
    (hmeas : ∀ γ : Γ, AEStronglyMeasurable (m γ) pr)
    (hms : ∀ γ : Γ, (∫⁻ w, ENNReal.ofReal (m γ w ^ 2) ∂pr) ≤
      ENNReal.ofReal (Qbar * (∫ w, (γ : Lp ℝ 2 pr) w ^ 2 ∂pr) ^ q)) :
    (∀ γ : Γ, MemLp (m γ) 2 pr ∧ Integrable (m γ) pr ∧
      Integrable (fun ω => m γ (W ω)) P) ∧
    (∀ (γ : Γ) (α : Lp ℝ 2 pr),
      Integrable (fun w => α w * (γ : Lp ℝ 2 pr) w) pr ∧
      Integrable (fun ω => m γ (W ω) + α (W ω) *
        (Y ω - (γ : Lp ℝ 2 pr) (W ω))) P) ∧
    ∃ F : Γ.topologicalClosure →L[ℝ] ℝ,
      (∀ γ : Γ, F (Γ.inclusion Γ.le_topologicalClosure γ) = ∫ w, m γ w ∂pr) ∧
      let αmin := (InnerProductSpace.toDual ℝ Γ.topologicalClosure).symm F
      let ℓ := F.comp ((Γ.inclusion Γ.le_topologicalClosure).mkContinuous 1
        (by intro γ; simp))
      Represents pr Γ m (αmin : Lp ℝ 2 pr) ∧
      (∀ β : Γ.topologicalClosure, Represents pr Γ m (β : Lp ℝ 2 pr) → β = αmin) ∧
      (∀ α : Lp ℝ 2 pr, Represents pr Γ m α →
        Γ.topologicalClosure.orthogonalProjectionOnto α = αmin ∧ ‖αmin‖ ≤ ‖α‖) ∧
      ‖αmin‖ = ‖ℓ‖ ∧ ‖ℓ‖ ≤ Real.sqrt Qbar ∧
      ((∀ α : Γ, (∫ ω, (α : Lp ℝ 2 pr) (W ω) *
          (Y ω - (γ₀ : Lp ℝ 2 pr) (W ω)) ∂P) = 0) →
        ∀ γ α : Γ,
          θ₀ = (∫ ω, m γ₀ (W ω) + (α : Lp ℝ 2 pr) (W ω) *
            (Y ω - (γ₀ : Lp ℝ 2 pr) (W ω)) ∂P) ∧
          θ₀ = ∫ ω, m γ (W ω) + (αmin : Lp ℝ 2 pr) (W ω) *
            (Y ω - (γ : Lp ℝ 2 pr) (W ω)) ∂P)

end WantedExt.Biology.RieszRepresenterWanted
