/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.MeasureTheory.VectorMeasure.SignedMeasureVector
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import MathlibExt.MeasureTheory.VectorMeasure.RegularVariation

/-! Concrete checks of vectors of signed measures on `Bool`. The quarter turn `(a, b) ↦ (-b, a)`,
whose matrix is not symmetric, sends `(δ_false, δ_true)` to `(-δ_true, δ_false)`, at every
measurable set and in the integrals of the indicator of `{false}`, `(1, 0) ↦ (0, 1)`, and `-1`
negates it. For `δ_true` and `δ_false`, the supremum of
`|σ(B) - τ(B)|` over the measurable sets is `1`, half of Mathlib's total variation distance `2`.
For `ν = δ_false - δ_true` and the indicator of `{false}`, the integral is `1`, which is also
`sup_B |ν(B)|`, so the bound `eNorm_integral_le_iSup` is attained. -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace MathlibExtTest.SignedMeasureVector

-- The signed measures `δ_false` and `δ_true`.
def μ : Fin 2 → SignedMeasure Bool := fun i => (Measure.dirac (decide (i = 1))).toSignedMeasure

-- The quarter turn `(a, b) ↦ (-b, a)` of `ℝ²`, as a linear map: swap the coordinates, then
-- negate the first.
def rot : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
      if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

theorem rot_apply (v : EuclideanSpace ℝ (Fin 2)) : rot v = WithLp.toLp 2 ![-v 1, v 0] := by
  ext i
  fin_cases i <;> simp [rot, Equiv.piCongrLeft'_apply]

-- The image of `(δ_false, δ_true)` under the quarter turn is `(-δ_true, δ_false)` on the
-- measurable sets.
example (B : Set Bool) (hB : MeasurableSet B) :
    SignedMeasure.mapVector rot μ 0 B = -(Measure.dirac true).real B ∧
      SignedMeasure.mapVector rot μ 1 B = (Measure.dirac false).real B := by
  simp [SignedMeasure.mapVector_apply, rot_apply, μ, Measure.toSignedMeasure_apply_measurable hB]

-- The map `-1` negates the vector.
example : SignedMeasure.mapVector (-LinearMap.id) μ = -μ := SignedMeasure.mapVector_neg_id μ

-- The integrals of the indicator of `{false}` against `(δ_false, δ_true)` are `(1, 0)`, and
-- against its image under the quarter turn `(0, 1)`.
example : (WithLp.toLp 2 fun k => ∫ᵛ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x
    ∂<•SignedMeasure.mapVector rot μ k : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 1] := by
  rw [SignedMeasure.integral_mapVector rot μ
    (measurable_const.indicator (measurableSet_singleton false)) fun x => by
      by_cases hx : x ∈ ({false} : Set Bool) <;> simp [hx]]
  have h : (WithLp.toLp 2 fun j => ∫ᵛ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x
      ∂<•μ j : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![1, 0] := by
    ext j
    fin_cases j <;> simp [μ]
  rw [h, rot_apply]
  ext i
  fin_cases i <;> simp

-- For `δ_true` and `δ_false`, `sup_B |σ(B) - τ(B)| = 1`, and the total variation distance is `2`.
example : (⨆ (B : Set Bool) (_ : MeasurableSet B),
      ‖(Measure.dirac true).toSignedMeasure B - (Measure.dirac false).toSignedMeasure B‖ₑ) = 1 ∧
    VectorMeasure.etvDist (Measure.dirac true).toSignedMeasure
      (Measure.dirac false).toSignedMeasure = 2 := by
  have hsup : (⨆ (B : Set Bool) (_ : MeasurableSet B),
      ‖(Measure.dirac true).toSignedMeasure B - (Measure.dirac false).toSignedMeasure B‖ₑ) = 1 := by
    refine le_antisymm (iSup₂_le fun B hB => ?_) (le_iSup₂_of_le {true}
      (measurableSet_singleton true) ?_)
    · rw [Measure.toSignedMeasure_apply_measurable hB, Measure.toSignedMeasure_apply_measurable hB,
        Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_one.2 ?_
      by_cases ht : true ∈ B <;> by_cases hf : false ∈ B <;> simp [ht, hf]
    · rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton true),
        Measure.toSignedMeasure_apply_measurable (measurableSet_singleton true)]
      simp
  refine ⟨hsup, ?_⟩
  rw [← SignedMeasure.two_mul_iSup_eNorm_sub_eq_etvDist _ _
    (by simp), hsup, mul_one]

-- For `ν = δ_false - δ_true` and the indicator of `{false}`, `|∫ g dν| = 1 = sup_B |ν(B)|`.
example : ‖∫ᵛ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x
      ∂<•((Measure.dirac false).toSignedMeasure - (Measure.dirac true).toSignedMeasure)‖ₑ = 1 ∧
    (⨆ (B : Set Bool) (_ : MeasurableSet B),
      ‖((Measure.dirac false).toSignedMeasure - (Measure.dirac true).toSignedMeasure) B‖ₑ) = 1 := by
  have hg : Measurable (({false} : Set Bool).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator (measurableSet_singleton false)
  have hg01 : ∀ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x ∈ Icc (0 : ℝ) 1 :=
    fun x => by by_cases hx : x ∈ ({false} : Set Bool) <;> simp [hx]
  have hint : ∫ᵛ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x
      ∂<•((Measure.dirac false).toSignedMeasure - (Measure.dirac true).toSignedMeasure) = 1 := by
    have hi : ∀ ν : SignedMeasure Bool,
        ν.Integrable (({false} : Set Bool).indicator fun _ => (1 : ℝ)) := fun ν => by
      have := SignedMeasure.isFiniteMeasure_variation ν
      exact Integrable.of_mem_Icc 0 1 hg.aemeasurable (Filter.Eventually.of_forall hg01)
        (μ := ν.variation)
    rw [VectorMeasure.integral_sub_vectorMeasure (hi _) (hi _),
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
    simp
  have hle := SignedMeasure.eNorm_integral_le_iSup
    ((Measure.dirac false).toSignedMeasure - (Measure.dirac true).toSignedMeasure) hg hg01
  have hsup : (⨆ (B : Set Bool) (_ : MeasurableSet B),
      ‖((Measure.dirac false).toSignedMeasure - (Measure.dirac true).toSignedMeasure) B‖ₑ) ≤ 1 :=
    iSup₂_le fun B hB => by
      rw [sub_apply, Measure.toSignedMeasure_apply_measurable hB,
        Measure.toSignedMeasure_apply_measurable hB, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_one.2 ?_
      by_cases ht : true ∈ B <;> by_cases hf : false ∈ B <;> simp [ht, hf]
  rw [hint] at hle ⊢
  simp only [eNorm_one] at hle ⊢
  exact ⟨trivial, le_antisymm hsup hle⟩

end MathlibExtTest.SignedMeasureVector
