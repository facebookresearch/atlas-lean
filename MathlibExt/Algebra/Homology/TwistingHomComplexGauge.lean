/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TwistingCochainGauge
public import MathlibExt.Algebra.Homology.TwistingHomComplexModule
public import MathlibExt.Algebra.Homology.Convolution.ModuleGauge

/-!
# ModuleCat specialization of the generic convolution gauge owner

The original module-category statements, inverse laws and component formulas
specialize the generic coefficient-category constructions without new inputs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C A : CochainComplex (ModuleCat R) ℤ}
variable [∀ (X Y : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X Y]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (W X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [MonObj A] [ComonObj C]

private theorem twistedHomComplexModule_congr {τ σ : HomComplex.Cochain C A 1}
    (h : τ = σ)
    (hτ : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (hσ : HomComplex.δ 1 (1 + 1) σ + conv σ σ = 0) :
    twistedHomComplexModule τ hτ = twistedHomComplexModule σ hσ := by
  cases h
  rfl

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistConjugate_add {n : ℤ} (u v : HomComplex.Cochain C A 0)
    (f g : HomComplex.Cochain C A n) :
    twistConjugate u v (f + g) = twistConjugate u v f + twistConjugate u v g := by
  exact Convolution.twistConjugate_add u v f g

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistConjugate_smul {n : ℤ} (k : R) (u v : HomComplex.Cochain C A 0)
    (f : HomComplex.Cochain C A n) :
    twistConjugate u v (k • f) = k • twistConjugate u v f := by
  exact Convolution.twistConjugate_smul k u v f

/-- The corresponding generic construction or law, specialized to modules. -/
def twistConjugateLinear (u v : HomComplex.Cochain C A 0) (n : ℤ) :
    HomComplex.Cochain C A n →ₗ[R] HomComplex.Cochain C A n :=
  Convolution.twistConjugateLinear u v n

/-- The corresponding generic construction or law, specialized to modules. -/
theorem gaugeTwist_isMC (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A))
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) :
    HomComplex.δ 1 (1 + 1) (gaugeTwist τ u v) +
      conv (gaugeTwist τ u v) (gaugeTwist τ u v) = 0 := by
  exact Convolution.gaugeTwist_isMC τ u v huv hvu hMC

/-- The corresponding generic construction or law, specialized to modules. -/
def twistedHomComplexGaugeIso (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A))
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) :
    twistedHomComplexModule τ hMC ≅
      twistedHomComplexModule (gaugeTwist τ u v) (gaugeTwist_isMC τ u v huv hvu hMC) :=
  Convolution.twistedHomComplexGaugeIso τ u v huv hvu hMC

/-- The corresponding generic construction or law, specialized to modules. -/
@[simp]
theorem twistedHomComplexGaugeIso_hom_f_apply (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A))
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (n : ℤ) (f : HomComplex.Cochain C A n) :
    (((twistedHomComplexGaugeIso τ u v huv hvu hMC).hom).f n).hom f =
      twistConjugate u v f := by
  exact Convolution.twistedHomComplexGaugeIso_hom_f_apply τ u v huv hvu hMC n f

/-- The corresponding generic construction or law, specialized to modules. -/
@[simp]
theorem twistedHomComplexGaugeIso_inv_f_apply (τ : HomComplex.Cochain C A 1)
    (u v : HomComplex.Cochain C A 0)
    (huv : conv u v = convOne (R := R) (C := C) (A := A))
    (hvu : conv v u = convOne (R := R) (C := C) (A := A))
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0)
    (n : ℤ) (f : HomComplex.Cochain C A n) :
    (((twistedHomComplexGaugeIso τ u v huv hvu hMC).inv).f n).hom f =
      twistConjugate v u f := by
  exact Convolution.twistedHomComplexGaugeIso_inv_f_apply τ u v huv hvu hMC n f

/-- The corresponding generic construction or law, specialized to modules. -/
theorem conv_inversePairs_comp (u₁ v₁ u₂ v₂ : HomComplex.Cochain C A 0)
    (huv₁ : conv u₁ v₁ = convOne (R := R) (C := C) (A := A))
    (huv₂ : conv u₂ v₂ = convOne (R := R) (C := C) (A := A)) :
    conv (conv u₂ u₁) (conv v₁ v₂) = convOne (R := R) (C := C) (A := A) := by
  exact Convolution.conv_inversePairs_comp u₁ v₁ u₂ v₂ huv₁ huv₂

/-- The corresponding generic construction or law, specialized to modules. -/
theorem twistedHomComplexGaugeIso_comp (τ : HomComplex.Cochain C A 1)
    (u₁ v₁ u₂ v₂ : HomComplex.Cochain C A 0)
    (huv₁ : conv u₁ v₁ = convOne (R := R) (C := C) (A := A))
    (hvu₁ : conv v₁ u₁ = convOne (R := R) (C := C) (A := A))
    (huv₂ : conv u₂ v₂ = convOne (R := R) (C := C) (A := A))
    (hvu₂ : conv v₂ u₂ = convOne (R := R) (C := C) (A := A))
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
  exact Convolution.twistedHomComplexGaugeIso_comp τ u₁ v₁ u₂ v₂ huv₁ hvu₁ huv₂ hvu₂ hMC

end CochainComplex
