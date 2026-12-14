/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Convolution.Gauge
public import MathlibExt.Algebra.Homology.Convolution.Module

/-!
# Gauge isomorphisms of the R-linear twisting Hom complexes

Conjugation by degree-zero convolution inverses is R-linear and intertwines the
actual raw differentials. The target MC equation follows from curvature
preservation. These maps therefore give an isomorphism of the constructed
twisting Hom complexes, with the original conjugation and inverse as its
components. Composition uses the proved gauge formula to identify the targets.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

namespace CochainComplex.Convolution

variable {R : Type w} [CommRing R] {V : Type u} [Category.{v} V]
  [Preadditive V] [HasZeroObject V] [Linear R V]
  [MonoidalCategory V] [MonoidalPreadditive V] [MonoidalLinear R V]
  {C A : CochainComplex V ℤ}
  [∀ (X Y : GradedObject ℤ V), GradedObject.HasTensor X Y]
  [∀ (X : V), PreservesColimit (Functor.empty.{0} V)
    ((curriedTensor V).obj X)]
  [∀ (X : V), PreservesColimit (Functor.empty.{0} V)
    ((curriedTensor V).flip.obj X)]
  [∀ (W X Y Z : GradedObject ℤ V), GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ (X Y Z : GradedObject ℤ V), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ V), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [MonObj A] [ComonObj C]

private theorem cochainCast_v {a b : ℤ} (h : a = b)
    (f : HomComplex.Cochain C A a) (r s : ℤ) (hrs : r + b = s) :
    (cast (congrArg (HomComplex.Cochain C A) h) f).v r s hrs =
      f.v r s (by omega) := by
  subst h
  rfl

/-- Gauge conjugation is additive in every original integer degree. -/
theorem twistConjugate_add {n : ℤ} (u v : HomComplex.Cochain C A 0)
    (f g : HomComplex.Cochain C A n) :
    twistConjugate u v (f + g) = twistConjugate u v f + twistConjugate u v g := by
  unfold twistConjugate
  rw [conv_add_right, conv_add_left]
  apply HomComplex.Cochain.ext
  intro r s hrs
  simp only [cochainCast_v, HomComplex.Cochain.add_v]

/-- Gauge conjugation is R-linear, using the original convolution scalar laws. -/
theorem twistConjugate_smul {n : ℤ} (k : R) (u v : HomComplex.Cochain C A 0)
    (f : HomComplex.Cochain C A n) :
    twistConjugate u v (k • f) = k • twistConjugate u v f := by
  unfold twistConjugate
  rw [conv_smul_right_R, conv_smul_left_R]
  apply HomComplex.Cochain.ext
  intro r s hrs
  simp only [cochainCast_v, HomComplex.Cochain.smul_v]

/-- The actual R-linear map underlying homogeneous gauge conjugation. -/
def twistConjugateLinear (u v : HomComplex.Cochain C A 0) (n : ℤ) :
    HomComplex.Cochain C A n →ₗ[R] HomComplex.Cochain C A n where
  toFun := twistConjugate u v
  map_add' := twistConjugate_add u v
  map_smul' := fun k f => twistConjugate_smul k u v f

/-- The target MC equation is earned from the original source equation. -/
theorem gaugeTwist_isMC (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (V := V) (C := C) (A := A))
    (hvu : conv v u = convOne (V := V) (C := C) (A := A))
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) :
    HomComplex.δ 1 (1 + 1) (gaugeTwist τ u v) +
      conv (gaugeTwist τ u v) (gaugeTwist τ u v) = 0 :=
  (gaugeTwist_curvature_eq_zero_iff τ u v huv hvu).2 hMC

private theorem inverseGauge_twistedDifferential {n : ℤ}
    (τ : HomComplex.Cochain C A 1) (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (V := V) (C := C) (A := A))
    (hvu : conv v u = convOne (V := V) (C := C) (A := A))
    (f : HomComplex.Cochain C A n) :
    twistedDifferential τ (twistConjugate v u f) =
      twistConjugate v u (twistedDifferential (gaugeTwist τ u v) f) := by
  have h := congrArg (twistConjugate v u)
    (gaugeTwist_twistedDifferential τ u v huv hvu (twistConjugate v u f))
  rw [twistConjugate_inverse v u huv, twistConjugate_inverse u v hvu] at h
  exact h.symm

/-- Actual gauge isomorphism of the constructed R-linear twisting complexes.
Only the original source MC equation is an input. -/
def twistedHomComplexGaugeIso (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (V := V) (C := C) (A := A))
    (hvu : conv v u = convOne (V := V) (C := C) (A := A))
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) :
    twistedHomComplexModule τ hMC ≅
      twistedHomComplexModule (gaugeTwist τ u v) (gaugeTwist_isMC τ u v huv hvu hMC) where
  hom :=
    { f := fun n => ModuleCat.ofHom (twistConjugateLinear u v n)
      comm' := by
        intro i j hij
        have h : i + 1 = j := by simpa [ComplexShape.up_Rel] using hij
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        change twistedDifferentialLinear (gaugeTwist τ u v) i j (twistConjugate u v f) =
          twistConjugate u v (twistedDifferentialLinear τ i j f)
        simp only [twistedDifferentialLinear, dite_eq_left h]
        cases h
        exact gaugeTwist_twistedDifferential τ u v huv hvu f }
  inv :=
    { f := fun n => ModuleCat.ofHom (twistConjugateLinear v u n)
      comm' := by
        intro i j hij
        have h : i + 1 = j := by simpa [ComplexShape.up_Rel] using hij
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        change twistedDifferentialLinear τ i j (twistConjugate v u f) =
          twistConjugate v u (twistedDifferentialLinear (gaugeTwist τ u v) i j f)
        simp only [twistedDifferentialLinear, dite_eq_left h]
        cases h
        exact inverseGauge_twistedDifferential τ u v huv hvu f }
  hom_inv_id := by
    apply HomologicalComplex.hom_f_injective
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change twistConjugate v u (twistConjugate u v f) = f
    exact twistConjugate_inverse u v hvu f
  inv_hom_id := by
    apply HomologicalComplex.hom_f_injective
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change twistConjugate u v (twistConjugate v u f) = f
    exact twistConjugate_inverse v u huv f

/-- The forward component is the original R-linear gauge conjugation. -/
@[simp]
theorem twistedHomComplexGaugeIso_hom_f_apply (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (V := V) (C := C) (A := A))
    (hvu : conv v u = convOne (V := V) (C := C) (A := A))
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (n : ℤ) (f : HomComplex.Cochain C A n) :
    (((twistedHomComplexGaugeIso τ u v huv hvu hMC).hom).f n).hom f =
      twistConjugate u v f := rfl

/-- The inverse component is conjugation by the original inverse pair. -/
@[simp]
theorem twistedHomComplexGaugeIso_inv_f_apply (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (V := V) (C := C) (A := A))
    (hvu : conv v u = convOne (V := V) (C := C) (A := A))
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (n : ℤ) (f : HomComplex.Cochain C A n) :
    (((twistedHomComplexGaugeIso τ u v huv hvu hMC).inv).f n).hom f =
      twistConjugate v u f := rfl

/-- Convolution inverse pairs compose in the same orders as gauge changes. -/
theorem conv_inversePairs_comp (u₁ v₁ u₂ v₂ : HomComplex.Cochain C A 0)
    (huv₁ : conv u₁ v₁ = convOne (V := V) (C := C) (A := A))
    (huv₂ : conv u₂ v₂ = convOne (V := V) (C := C) (A := A)) :
    conv (conv u₂ u₁) (conv v₁ v₂) = convOne (V := V) (C := C) (A := A) := by
  have hA : conv (conv u₂ u₁) (conv v₁ v₂) = conv u₂ (conv u₁ (conv v₁ v₂)) := by
    simpa using conv_assoc u₂ u₁ (conv v₁ v₂)
  have hB : conv (conv u₁ v₁) v₂ = conv u₁ (conv v₁ v₂) := by
    simpa using conv_assoc u₁ v₁ v₂
  have hUnit : conv (convOne (V := V) (C := C) (A := A)) v₂ = v₂ := by
    simpa using conv_one_left v₂
  rw [hA, ← hB, huv₁, hUnit, huv₂]

private theorem twistedHomComplexModule_congr {τ σ : HomComplex.Cochain C A 1}
    (h : τ = σ)
    (hτ : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (hσ : HomComplex.δ 1 (1 + 1) σ + conv σ σ = 0) :
    twistedHomComplexModule τ hτ = twistedHomComplexModule σ hσ := by
  cases h
  rfl

private theorem twistedModule_eqToIso_f {τ σ : HomComplex.Cochain C A 1}
    (hτ : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (hσ : HomComplex.δ 1 (1 + 1) σ + conv σ σ = 0)
    (h : twistedHomComplexModule τ hτ = twistedHomComplexModule σ hσ) (n : ℤ) :
    ((eqToIso h).hom).f n = 𝟙 ((twistedHomComplexModule τ hτ).X n) := by
  rw [eqToIso.hom, HomologicalComplex.eqToHom_f]
  exact eqToHom_refl _ _

/-- The actual composed isomorphism equals the isomorphism of the composed
inverse pair, after the target equality earned by the gauge composition law. -/
theorem twistedHomComplexGaugeIso_comp (τ : HomComplex.Cochain C A 1)
    (u₁ v₁ u₂ v₂ : HomComplex.Cochain C A 0)
    (huv₁ : conv u₁ v₁ = convOne (V := V) (C := C) (A := A))
    (hvu₁ : conv v₁ u₁ = convOne (V := V) (C := C) (A := A))
    (huv₂ : conv u₂ v₂ = convOne (V := V) (C := C) (A := A))
    (hvu₂ : conv v₂ u₂ = convOne (V := V) (C := C) (A := A))
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) :
    let u := conv u₂ u₁
    let v := conv v₁ v₂
    let huv := conv_inversePairs_comp u₁ v₁ u₂ v₂ huv₁ huv₂
    let hvu := conv_inversePairs_comp v₂ u₂ v₁ u₁ hvu₂ hvu₁
    let h₁ := gaugeTwist_isMC τ u₁ v₁ huv₁ hvu₁ hMC
    let h₂ := gaugeTwist_isMC (gaugeTwist τ u₁ v₁) u₂ v₂ huv₂ hvu₂ h₁
    let hC := gaugeTwist_isMC τ u v huv hvu hMC
    (twistedHomComplexGaugeIso τ u₁ v₁ huv₁ hvu₁ hMC ≪≫
      twistedHomComplexGaugeIso (gaugeTwist τ u₁ v₁) u₂ v₂ huv₂ hvu₂ h₁) ≪≫
        eqToIso (by exact twistedHomComplexModule_congr
          (gaugeTwist_comp τ u₁ v₁ u₂ v₂ huv₁ hvu₁ huv₂ hvu₂) h₂ hC) =
      twistedHomComplexGaugeIso τ u v huv hvu hMC := by
  dsimp only
  apply Iso.ext
  apply HomologicalComplex.hom_f_injective
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  simp only [Iso.trans_hom, HomologicalComplex.comp_f, twistedModule_eqToIso_f,
    Category.comp_id]
  change twistConjugate u₂ v₂ (twistConjugate u₁ v₁ f) =
    twistConjugate (conv u₂ u₁) (conv v₁ v₂) f
  exact twistConjugate_comp u₁ v₁ u₂ v₂ f

end CochainComplex.Convolution
