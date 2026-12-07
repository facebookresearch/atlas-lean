/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.Composition
import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.DerivedComputation
import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.OriginalRestrictionComparison
import MathlibExt.Algebra.Homology.DerivedTensor.PrincipalTor
import Mathlib.Algebra.Module.Opposite
import Mathlib.Data.ZMod.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Unbounded integral coefficient and scalar-tower callers

The coefficient complex has the target residue scalar module in every integer degree and
zero differential. The full-derived projection formula applies to this actual unbounded
object. The scalar tower ℤ→ℤ/4ℤ→ℤ/2ℤ exercises actual composite extension, its projective
model comparison and exact derived restriction; no scalar-flatness condition is introduced.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite

namespace MathlibExtTest.DerivedTensor.BaseChange.UnboundedIntegralTower

private abbrev R := ℤᵐᵒᵖ
private abbrev S := (ZMod 4)ᵐᵒᵖ
private abbrev T := (ZMod 2)ᵐᵒᵖ
private def f : R →+* S := (Int.castRingHom (ZMod 4)).op
private def g : S →+* T := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).op
private abbrev Y := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2

private theorem twoRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private abbrev Q := ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 2 twoRegular
private abbrev P := Q.cochainComplex

private def coefficients : CochainComplex (ModuleCat.{0} T) ℤ where
  X _ := 𝟙_ (ModuleCat.{0} T)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private theorem unboundedAbove (d : ℤ) : ¬ coefficients.IsStrictlyLE d := by
  intro h
  letI : coefficients.IsStrictlyLE d := h
  have hz := coefficients.isZero_of_isStrictlyLE d (d + 1) (by omega)
  have hid : (𝟙 (𝟙_ (ModuleCat.{0} T)) : 𝟙_ (ModuleCat.{0} T) ⟶ 𝟙_ (ModuleCat.{0} T)) = 0 :=
    hz.eq_of_src _ _
  exact (by decide : (1 : ZMod 2) ≠ 0)
    (congrArg MulOpposite.unop (ConcreteCategory.congr_hom hid (op (1 : ZMod 2))))

example : (ModuleCat.DerivedTensor.BaseChange.extension (g.comp f)).obj P ≅
    (ModuleCat.DerivedTensor.BaseChange.extension g).obj
      ((ModuleCat.DerivedTensor.BaseChange.extension f).obj P) :=
  ModuleCat.DerivedTensor.BaseChange.extensionCompIso f g P

example (d : ℤ) : ¬ coefficients.IsStrictlyLE d := unboundedAbove d

section Derived

variable [HasDerivedCategory (ModuleCat.{0} R)] [HasDerivedCategory (ModuleCat.{0} S)]
  [HasDerivedCategory (ModuleCat.{0} T)]

example : ModuleCat.DerivedTensor.BaseChange.derivedRestriction (g.comp f) ≅
    ModuleCat.DerivedTensor.BaseChange.derivedRestriction g ⋙
      ModuleCat.DerivedTensor.BaseChange.derivedRestriction f :=
  ModuleCat.DerivedTensor.BaseChange.derivedRestrictionComp f g

example : ModuleCat.DerivedTensor.BaseChange.baseChangedTensor (g.comp f) P 0 ≅
    ModuleCat.DerivedTensor.BaseChange.nestedBaseChangedTensor f g P 0 :=
  ModuleCat.DerivedTensor.BaseChange.baseChangedTensorCompIso f g P 0

example : (ModuleCat.DerivedTensor.BaseChange.baseChangedTensor (g.comp f) P 0 ⋙
      ModuleCat.DerivedTensor.BaseChange.derivedRestriction (g.comp f)).obj
        (DerivedCategory.Q.obj coefficients) ≅
    (ModuleCat.DerivedTensor.BaseChange.derivedRestriction (g.comp f) ⋙
      ModuleCat.DerivedTensor.boundedProjectiveLocalizedTensor P 0).obj
        (DerivedCategory.Q.obj coefficients) :=
  (ModuleCat.DerivedTensor.BaseChange.derivedProjectionFormula (g.comp f) P 0).app
    (DerivedCategory.Q.obj coefficients)

example : ModuleCat.DerivedTensor.BaseChange.derivedRestriction (RingHom.id R) ≅
    𝟭 (DerivedCategory (ModuleCat.{0} R)) :=
  ModuleCat.DerivedTensor.BaseChange.derivedRestrictionId

end Derived

end MathlibExtTest.DerivedTensor.BaseChange.UnboundedIntegralTower
