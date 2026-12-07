/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.DerivedTensor.LocalizedTensorShift
import MathlibExt.Algebra.Homology.DerivedTensor.PrincipalTor
import Mathlib.Algebra.Module.Opposite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
meta import Lean.Elab.Tactic.Omega

/-!
# Integral readouts of the full-derived fixed-projective tensor functor

Take the actual regular-by-two projective resolution of ℤ/2ℤ. The coefficient complex has
ℤ/4ℤ in every integer degree and zero differential, so it is unbounded and degreewise
nonflat. The degree-zero coefficient module is an actual cochain retract of that complex.

The full-derived tensor functor maps both the inclusion and projection. The existing
principal Tor comparison supplies the nonzero class detected by 2 modulo 4 in degree -1.
Its image in the unbounded coefficient value is nonzero, since the actual projection reads
it back. A different native projective model gives the same nonzero readout via the earned
bounded-projective comparison. No global replacement functor or nonzero-class premise is used.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite

namespace MathlibExtTest.DerivedTensor.LocalizedUnboundedIntegral

private abbrev S := ℤᵐᵒᵖ
private abbrev C := ModuleCat.{0} S
private abbrev Y : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2
private abbrev X : C :=
  letI : Module S (ZMod 4)ᵐᵒᵖ := Module.compHom _ (Int.castRingHom (ZMod 4)).op
  ModuleCat.of S (ZMod 4)ᵐᵒᵖ

private theorem twoRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private abbrev Q := ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 2 twoRegular
private abbrev P := Q.cochainComplex

private def coefficients : CochainComplex C ℤ where
  X _ := X
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private theorem coefficient_not_flat : ¬ Module.Flat S X := by
  intro h
  letI : Module.Flat S X := h
  have hr : IsRegular (op (4 : ℤ) : S) :=
    ⟨by intro x y h; exact mul_left_cancel₀ (by decide : (op (4 : ℤ) : S) ≠ 0) h,
     by intro x y h; exact mul_right_cancel₀ (by decide : (op (4 : ℤ) : S) ≠ 0) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := X) hr
  have hz : (op (4 : ℤ) : S) • (op (1 : ZMod 4) : X) =
      (op (4 : ℤ) : S) • (0 : X) := by
    apply MulOpposite.unop_injective
    decide
  exact (by decide : (1 : ZMod 4) ≠ 0) (congrArg MulOpposite.unop (hi hz))

private theorem coefficients_not_boundedAbove (d : ℤ) : ¬ coefficients.IsStrictlyLE d := by
  intro h
  letI : coefficients.IsStrictlyLE d := h
  have hz := coefficients.isZero_of_isStrictlyLE d (d + 1) (by omega)
  have hid : (𝟙 X : X ⟶ X) = 0 := hz.eq_of_src _ _
  exact (by decide : (1 : ZMod 4) ≠ 0)
    (congrArg MulOpposite.unop (ConcreteCategory.congr_hom hid (op (1 : ZMod 4))))

private theorem coefficients_not_boundedBelow (d : ℤ) : ¬ coefficients.IsStrictlyGE d := by
  intro h
  letI : coefficients.IsStrictlyGE d := h
  have hz := coefficients.isZero_of_isStrictlyGE d (d - 1) (by omega)
  have hid : (𝟙 X : X ⟶ X) = 0 := hz.eq_of_src _ _
  exact (by decide : (1 : ZMod 4) ≠ 0)
    (congrArg MulOpposite.unop (ConcreteCategory.congr_hom hid (op (1 : ZMod 4))))

private abbrev singleCoefficient :=
  (ModuleCat.DerivedTensor.KFlatReplacement.moduleComplex (R := S)).obj X

private def inclusion : singleCoefficient ⟶ coefficients :=
  HomologicalComplex.mkHomFromSingle (𝟙 X) (fun i _ => by
    simp only [coefficients, Category.comp_zero])

private def projection : coefficients ⟶ singleCoefficient :=
  HomologicalComplex.mkHomToSingle (𝟙 X) (fun i _ => by
    simp only [coefficients, Category.zero_comp])

private theorem inclusion_projection : inclusion ≫ projection = 𝟙 singleCoefficient := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [inclusion, projection, HomologicalComplex.comp_f,
    HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.mkHomToSingle_f,
    Category.comp_id, Category.id_comp, Iso.hom_inv_id, HomologicalComplex.id_f]

private def twoX : X := op (2 : ZMod 4)
private def kernelClass : ModuleCat.DerivedTensor.Principal.annihilator ℤ 2 X :=
  ⟨twoX, by apply MulOpposite.unop_injective; decide⟩

private theorem kernelClass_ne_zero : kernelClass ≠ 0 := by
  intro h
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg (fun x => x.val.unop) h)

example : ¬ Module.Flat S X := coefficient_not_flat

example (i : ℤ) : ¬ Module.Flat S (coefficients.X i) := coefficient_not_flat

example (d : ℤ) : ¬ coefficients.IsStrictlyLE d ∧ ¬ coefficients.IsStrictlyGE d :=
  ⟨coefficients_not_boundedAbove d, coefficients_not_boundedBelow d⟩

section Derived

variable [HasDerivedCategory C]

local instance : ModuleCat.DerivedTensor.IsKFlat P :=
  ModuleCat.DerivedTensor.projectiveResolution_uniform_isKFlat Q

private abbrev T := ModuleCat.DerivedTensor.boundedProjectiveLocalizedTensor P 0
private abbrev H := DerivedCategory.homologyFunctor C (-1)
private abbrev singleValue := H.obj (T.obj (DerivedCategory.Q.obj singleCoefficient))
private abbrev unboundedValue := H.obj (T.obj (DerivedCategory.Q.obj coefficients))

private def comparison : singleValue ≅
    ModuleCat.DerivedTensor.Principal.annihilator ℤ 2 X :=
  (Functor.isoWhiskerRight (ModuleCat.DerivedTensor.projectiveLocalizedModuleComparison Q) H ≪≫
    ModuleCat.DerivedTensor.Principal.factoryTorOneNatIso ℤ 2 twoRegular).app X

private def singleXi : singleValue := comparison.inv.hom kernelClass

private theorem comparison_singleXi : comparison.hom.hom singleXi = kernelClass :=
  ModuleCat.hom_inv_apply comparison kernelClass

private def unboundedXi : unboundedValue :=
  (H.map (T.map (DerivedCategory.Q.map inclusion))).hom singleXi

private def readout : unboundedValue ⟶
    ModuleCat.DerivedTensor.Principal.annihilator ℤ 2 X :=
  H.map (T.map (DerivedCategory.Q.map projection)) ≫ comparison.hom

private theorem readout_unboundedXi : readout.hom unboundedXi = kernelClass := by
  have h : H.map (T.map (DerivedCategory.Q.map inclusion)) ≫
      H.map (T.map (DerivedCategory.Q.map projection)) = 𝟙 singleValue := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, inclusion_projection,
      Functor.map_id, Functor.map_id, Functor.map_id]
  have hv := ConcreteCategory.congr_hom h singleXi
  exact (congrArg comparison.hom.hom hv).trans comparison_singleXi

private theorem unboundedXi_ne_zero : unboundedXi ≠ 0 := by
  intro h
  have hz := congrArg readout.hom h
  rw [map_zero] at hz
  exact kernelClass_ne_zero (readout_unboundedXi.symm.trans hz)

example : T.obj (DerivedCategory.Q.obj coefficients) ≅
    DerivedCategory.Q.obj (P ⊗ coefficients) :=
  ModuleCat.DerivedTensor.localizedTensorComputationObj P coefficients

example : T.map (DerivedCategory.Q.map inclusion) =
    (ModuleCat.DerivedTensor.localizedTensorComputationObj P singleCoefficient).hom ≫
      DerivedCategory.Q.map (P ◁ inclusion) ≫
        (ModuleCat.DerivedTensor.localizedTensorComputationObj P coefficients).inv :=
  ModuleCat.DerivedTensor.localizedTensorComputation_map P inclusion

example : T.obj (DerivedCategory.Q.obj (𝟙_ (CochainComplex C ℤ))) ≅ DerivedCategory.Q.obj P :=
  ModuleCat.DerivedTensor.localizedTensorCoefficientUnitIso P

example : unboundedXi ≠ 0 ∧ readout.hom unboundedXi = kernelClass :=
  ⟨unboundedXi_ne_zero, readout_unboundedXi⟩

example : 𝟭 (DerivedCategory C) ≅
    ModuleCat.DerivedTensor.localizedTensorLeft (𝟙_ (CochainComplex C ℤ)) :=
  ModuleCat.DerivedTensor.localizedTensorUnitIso.symm

example (n : ℤ) : shiftFunctor (DerivedCategory C) n ⋙ T ≅
    T ⋙ shiftFunctor (DerivedCategory C) n := T.commShiftIso n

private abbrev Q' := projectiveResolution Y
private def otherModelComparison : T ≅
    ModuleCat.DerivedTensor.boundedProjectiveLocalizedTensor Q'.cochainComplex 0 :=
  ModuleCat.DerivedTensor.boundedProjectiveLocalizedTensorComparison 0 0 Q.π' Q'.π'

private def otherXi : H.obj
    ((ModuleCat.DerivedTensor.boundedProjectiveLocalizedTensor Q'.cochainComplex 0).obj
      (DerivedCategory.Q.obj coefficients)) :=
  (H.mapIso (otherModelComparison.app (DerivedCategory.Q.obj coefficients))).hom.hom unboundedXi

example : otherXi ≠ 0 := by
  intro h
  let e := H.mapIso (otherModelComparison.app (DerivedCategory.Q.obj coefficients))
  have hi : Function.Injective e.hom.hom :=
    (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  exact unboundedXi_ne_zero (hi (h.trans e.hom.hom.map_zero.symm))


end Derived

end MathlibExtTest.DerivedTensor.LocalizedUnboundedIntegral
