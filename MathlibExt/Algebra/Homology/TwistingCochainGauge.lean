/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TwistingDifferentialIntertwiner
public import MathlibExt.Algebra.Homology.TwistingConvolutionUnit

/-!
# Gauge changes of raw degree-one twisting cochains

A pair of degree-zero convolution inverses computes the new twist
`(u⋆τ)⋆v − (δu)⋆v`. Its left and right intertwiner equations follow from that
formula. Conjugation intertwines the original raw operators and carries the
actual curvature to the new curvature. Successive changes compose in the
original convolution orders. No Maurer–Cartan assumption is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
  {C A : CochainComplex (ModuleCat R) ℤ}
  [∀ (X Y : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X Y]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)]
  [∀ (W X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [MonObj A] [ComonObj C]

private theorem conv_sub_left {m n : ℤ} (f g : HomComplex.Cochain C A m)
    (h : HomComplex.Cochain C A n) : conv (f - g) h = conv f h - conv g h := by
  have hneg : conv (-g) h = -conv g h := by
    apply eq_neg_of_add_eq_zero_left
    rw [← conv_add_left, neg_add_cancel, conv_zero_left]
  rw [sub_eq_add_neg, conv_add_left, hneg, sub_eq_add_neg]

private theorem conv_sub_right {m n : ℤ} (f : HomComplex.Cochain C A m)
    (g h : HomComplex.Cochain C A n) : conv f (g - h) = conv f g - conv f h := by
  have hneg : conv f (-h) = -conv f h := by
    apply eq_neg_of_add_eq_zero_left
    rw [← conv_add_right, neg_add_cancel, conv_zero_right]
  rw [sub_eq_add_neg, conv_add_right, hneg, sub_eq_add_neg]

private theorem cochainCast_v {a b : ℤ} (h : a = b)
    (f : HomComplex.Cochain C A a) (r s : ℤ) (hrs : r + b = s) :
    (cast (congrArg (HomComplex.Cochain C A) h) f).v r s hrs =
      f.v r s (by omega) := by
  subst h
  rfl

private theorem twistConjugate_unit {n : ℤ} (f : HomComplex.Cochain C A n) :
    twistConjugate (convOne (R := R) (C := C) (A := A)) convOne f = f := by
  apply HomComplex.Cochain.ext
  intro r s hrs
  have hR := HomComplex.Cochain.congr_v
    (conv_one_right (conv (convOne (R := R) (C := C) (A := A)) f)) r s (by omega)
  have hL := HomComplex.Cochain.congr_v (conv_one_left f) r s hrs
  simp only [cochainCast_v] at hR hL
  unfold twistConjugate
  rw [cochainCast_v]
  exact hR.trans hL

private theorem twistConjugate_zero {n : ℤ} (u v : HomComplex.Cochain C A 0) :
    twistConjugate u v (0 : HomComplex.Cochain C A n) = 0 := by
  apply HomComplex.Cochain.ext
  intro r s hrs
  simp only [twistConjugate, conv_zero_right, conv_zero_left,
    cochainCast_v, HomComplex.Cochain.zero_v]

/-- The raw twist computed from a degree-zero convolution inverse pair. -/
def gaugeTwist (τ : HomComplex.Cochain C A 1) (u v : HomComplex.Cochain C A 0) :
    HomComplex.Cochain C A 1 :=
  conv (conv u τ) v - conv (HomComplex.δ 0 1 u) v

/-- Multiplying the computed twist by the original gauge cochain recovers
the original connection equation. A left inverse is sufficient here. -/
theorem gaugeTwist_mul_source (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (hvu : conv v u = convOne (R := R) (C := C) (A := A)) :
    conv (gaugeTwist τ u v) u = conv u τ - HomComplex.δ 0 1 u := by
  unfold gaugeTwist
  rw [conv_sub_left]
  have hA : conv (conv (conv u τ) v) u = conv u τ := by
    calc
      _ = conv (conv u τ) (conv v u) := by simpa using conv_assoc (conv u τ) v u
      _ = _ := by rw [hvu]; simpa using conv_one_right (conv u τ)
  have hB : conv (conv (HomComplex.δ 0 1 u) v) u = HomComplex.δ 0 1 u := by
    calc
      _ = conv (HomComplex.δ 0 1 u) (conv v u) := by
        simpa using conv_assoc (HomComplex.δ 0 1 u) v u
      _ = _ := by rw [hvu]; simpa using conv_one_right (HomComplex.δ 0 1 u)
  rw [hA, hB]

/-- The left intertwiner equation is earned from the actual gauge formula. -/
theorem gaugeTwist_intertwiner (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (hvu : conv v u = convOne (R := R) (C := C) (A := A)) :
    mixedTwistedDifferential (gaugeTwist τ u v) τ u = 0 := by
  change HomComplex.δ 0 1 u + conv (gaugeTwist τ u v) u -
    (0 : ℤ).negOnePow • conv u τ = 0
  rw [Int.negOnePow_zero, one_smul, gaugeTwist_mul_source τ u v hvu]
  abel

/-- The inverse cochain earns the right intertwiner equation from both inverse
laws and the differential of the convolution unit. -/
theorem gaugeTwist_inverse_intertwiner (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A)) :
    mixedTwistedDifferential τ (gaugeTwist τ u v) v = 0 := by
  let σ := gaugeTwist τ u v
  let x := mixedTwistedDifferential τ σ v
  have hDvu : conv (HomComplex.δ 0 1 v) u + conv v (HomComplex.δ 0 1 u) = 0 := by
    have h := congrArg (HomComplex.δ 0 1) hvu
    have hL : HomComplex.δ 0 1 (conv v u) =
        conv (HomComplex.δ 0 1 v) u + conv v (HomComplex.δ 0 1 u) := by
      simpa only [Int.negOnePow_zero, one_smul] using conv_leibniz v u
    rw [hL, convOne_δ] at h
    exact h
  have hA : conv (conv τ v) u = τ := by
    calc
      _ = conv τ (conv v u) := by simpa using conv_assoc τ v u
      _ = τ := by rw [hvu]; simpa using conv_one_right τ
  have hB : conv (conv v σ) u = τ - conv v (HomComplex.δ 0 1 u) := by
    calc
      _ = conv v (conv σ u) := by simpa using conv_assoc v σ u
      _ = conv v (conv u τ) - conv v (HomComplex.δ 0 1 u) := by
        rw [gaugeTwist_mul_source τ u v hvu, conv_sub_right]
      _ = _ := by
        have hC : conv v (conv u τ) = τ := by
          calc
            _ = conv (conv v u) τ := by simpa using (conv_assoc v u τ).symm
            _ = τ := by rw [hvu]; simpa using conv_one_left τ
        rw [hC]
  have hXu : conv x u = 0 := by
    change conv (HomComplex.δ 0 1 v + conv τ v -
      (0 : ℤ).negOnePow • conv v σ) u = 0
    simp only [Int.negOnePow_zero, one_smul, conv_sub_left, conv_add_left]
    rw [hA, hB]
    convert hDvu using 1 <;> abel
  have h := congrArg (fun z : HomComplex.Cochain C A 1 => conv z v) hXu
  have hAssoc : conv (conv x u) v = conv x (conv u v) := by
    simpa using conv_assoc x u v
  have hUnit : conv x (convOne (R := R) (C := C) (A := A)) = x := by
    simpa using conv_one_right x
  rw [conv_zero_left, hAssoc, huv, hUnit] at h
  exact h

/-- A two-sided convolution inverse pair gives genuine change-of-twist
compatibility for all integer cochain degrees, without an MC equation. -/
theorem gaugeTwist_twistedDifferential {n : ℤ} (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A))
    (f : HomComplex.Cochain C A n) :
    twistedDifferential (gaugeTwist τ u v) (twistConjugate u v f) =
      twistConjugate u v (twistedDifferential τ f) :=
  twistConjugate_twistedDifferential (gaugeTwist τ u v) τ u v
    (gaugeTwist_intertwiner τ u v hvu) (gaugeTwist_inverse_intertwiner τ u v huv hvu) f

/-- The computed target curvature is the actual conjugate of the original
curvature, with no assumption that either curvature vanishes. -/
theorem gaugeTwist_curvature (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A)) :
    twistingCurvature (gaugeTwist τ u v) = twistConjugate u v (twistingCurvature τ) := by
  have h := twistConjugate_curvature (gaugeTwist τ u v) τ u v
    (gaugeTwist_intertwiner τ u v hvu)
  rw [huv] at h
  have hUnit : conv (twistingCurvature (gaugeTwist τ u v)) convOne =
      twistingCurvature (gaugeTwist τ u v) := by
    simpa using conv_one_right (twistingCurvature (gaugeTwist τ u v))
  rw [hUnit] at h
  exact h.symm

/-- Conjugation by the inverse pair recovers every original homogeneous cochain. -/
theorem twistConjugate_inverse {n : ℤ} (u v : HomComplex.Cochain C A 0)
    (hvu : conv v u = convOne (R := R) (C := C) (A := A))
    (f : HomComplex.Cochain C A n) :
    twistConjugate v u (twistConjugate u v f) = f := by
  rw [twistConjugate_comp]
  simp only [hvu, twistConjugate_unit]

/-- An invertible gauge change preserves and reflects the MC curvature equation. -/
theorem gaugeTwist_curvature_eq_zero_iff (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A)) :
    twistingCurvature (gaugeTwist τ u v) = 0 ↔ twistingCurvature τ = 0 := by
  rw [gaugeTwist_curvature τ u v huv hvu]
  constructor
  · intro h
    have h' := congrArg (twistConjugate v u) h
    rw [twistConjugate_inverse u v hvu, twistConjugate_zero] at h'
    exact h'
  · intro h
    rw [h, twistConjugate_zero]

/-- An actual intertwiner with a right convolution inverse uniquely determines
the target twist by the raw gauge formula. -/
theorem eq_gaugeTwist_of_intertwiner (σ τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (hu : mixedTwistedDifferential σ τ u = 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A)) :
    σ = gaugeTwist τ u v := by
  change HomComplex.δ 0 1 u + conv σ u - (0 : ℤ).negOnePow • conv u τ = 0 at hu
  simp only [Int.negOnePow_zero, one_smul] at hu
  have hσu : conv σ u = conv u τ - HomComplex.δ 0 1 u :=
    (eq_sub_iff_add_eq).2 ((add_comm _ _).trans (sub_eq_zero.mp hu))
  have h := congrArg (fun z : HomComplex.Cochain C A 1 => conv z v) hσu
  have hAssoc : conv (conv σ u) v = conv σ (conv u v) := by
    simpa using conv_assoc σ u v
  have hUnit : conv σ (convOne (R := R) (C := C) (A := A)) = σ := by
    simpa using conv_one_right σ
  rw [hAssoc, huv, hUnit, conv_sub_left] at h
  exact h

/-- Successive genuine gauge changes compose in the left order `u₂⋆u₁` and
the right order `v₁⋆v₂`. -/
theorem gaugeTwist_comp (τ : HomComplex.Cochain C A 1)
    (u₁ v₁ u₂ v₂ : HomComplex.Cochain C A 0)
    (huv₁ : conv u₁ v₁ = convOne (R := R) (C := C) (A := A))
    (hvu₁ : conv v₁ u₁ = convOne (R := R) (C := C) (A := A))
    (huv₂ : conv u₂ v₂ = convOne (R := R) (C := C) (A := A))
    (hvu₂ : conv v₂ u₂ = convOne (R := R) (C := C) (A := A)) :
    gaugeTwist (gaugeTwist τ u₁ v₁) u₂ v₂ =
      gaugeTwist τ (conv u₂ u₁) (conv v₁ v₂) := by
  have hComp : conv (conv u₂ u₁) (conv v₁ v₂) =
      convOne (R := R) (C := C) (A := A) := by
    have hA : conv (conv u₂ u₁) (conv v₁ v₂) = conv u₂ (conv u₁ (conv v₁ v₂)) := by
      simpa using conv_assoc u₂ u₁ (conv v₁ v₂)
    have hB : conv (conv u₁ v₁) v₂ = conv u₁ (conv v₁ v₂) := by
      simpa using conv_assoc u₁ v₁ v₂
    have hUnit : conv (convOne (R := R) (C := C) (A := A)) v₂ = v₂ := by
      simpa using conv_one_left v₂
    rw [hA, ← hB, huv₁, hUnit, huv₂]
  apply eq_gaugeTwist_of_intertwiner _ τ _ _ _ hComp
  exact mixedTwistedDifferential_intertwiner_comp
    (gaugeTwist τ u₁ v₁) (gaugeTwist (gaugeTwist τ u₁ v₁) u₂ v₂) τ u₁ u₂
    (gaugeTwist_intertwiner τ u₁ v₁ hvu₁)
    (gaugeTwist_intertwiner (gaugeTwist τ u₁ v₁) u₂ v₂ hvu₂)

end CochainComplex
