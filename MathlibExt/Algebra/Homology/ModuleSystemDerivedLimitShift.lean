/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ModuleSystemDerivedLimit
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift

/-!
# Native shift compatibility of the earned unbounded module-system Rlim

The actual native right-derived unit and the now earned model derivability
structure give native commutation of Rlim with every integer shift. The
commutation maps are the native universal right-derived shift comparisons.
Their naturality and the actual native unit square retain the original
cochain and derived maps. Native shift stability of K-injectivity also gives
computation of the same unit on shifted unbounded system models.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.ModuleSystemDerivedLimitShift

universe u

variable (R : Type u) [Ring R]

abbrev Sys := InverseSystemSmartKInjectives.Sys R

local instance : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard
local instance : HasDerivedCategory (Sys R) := HasDerivedCategory.standard
local instance : (InverseSystemUnboundedDerivedHolim.modelLocalizer
    (C := ModuleCat.{u} R)).IsRightDerivabilityStructure :=
  InverseSystemModelLocalization.model_isRightDerivabilityStructure R

abbrev RF := ModuleSystemDerivedLimit.derivedLimit R
abbrev nativeUnit := InverseSystemUnboundedDerivedHolim.unit (C := ModuleCat.{u} R)

/-- The native universal right-derived construction earns this shift structure. -/
local instance : (RF R).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift (RF R) (nativeUnit R)
    (InverseSystemUnboundedDerivedHolim.W (C := ModuleCat.{u} R)) ℤ

local instance : NatTrans.CommShift (nativeUnit R) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift (RF R) (nativeUnit R)
    (InverseSystemUnboundedDerivedHolim.W (C := ModuleCat.{u} R)) ℤ

def shiftIso (X : DerivedCategory (Sys R)) (n : ℤ) :
    (RF R).obj (X⟦n⟧) ≅ ((RF R).obj X)⟦n⟧ := ((RF R).commShiftIso n).app X

@[reassoc]
theorem shiftIso_naturality {X Y : DerivedCategory (Sys R)} (f : X ⟶ Y) (n : ℤ) :
    (RF R).map (f⟦n⟧') ≫ (shiftIso R Y n).hom =
      (shiftIso R X n).hom ≫ ((RF R).map f)⟦n⟧' :=
  (RF R).commShiftIso_hom_naturality f n

/-- This is the actual native derived-unit shift square, with no selected
comparison map or assumed desired shift isomorphism. -/
@[reassoc]
theorem unit_shift (I : CochainComplex (Sys R) ℤ) (n : ℤ) :
    ((InverseSystemUnboundedDerivedHolim.strictQ (C := ModuleCat.{u} R)).commShiftIso n).hom.app I ≫
        (ModuleSystemDerivedLimit.unit R I)⟦n⟧' =
      ModuleSystemDerivedLimit.unit R (I⟦n⟧) ≫
        ((DerivedCategory.Q ⋙ RF R).commShiftIso n).hom.app I :=
  NatTrans.shift_app_comm (nativeUnit R) n I

theorem shifted_unit_isIso (I : CochainComplex (Sys R) ℤ) [I.IsKInjective] (n : ℤ) :
    IsIso (ModuleSystemDerivedLimit.unit R (I⟦n⟧)) :=
  ModuleSystemDerivedLimit.unit_isIso_of_isKInjective R (I⟦n⟧)

end CochainComplex.ModuleSystemDerivedLimitShift
