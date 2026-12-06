/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Mod.ZeroObjects

/-!
# A zero carrier determines a zero module

The scalar is an arbitrary associative monoid in a closed monoidal category.
The constructed module zero gives a full module isomorphism from any module
whose carrier is zero, using the original maps in both directions.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe u v

namespace CategoryTheory.ModuleZeroObjectsTest

open Limits MonoidalCategory
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [MonoidalClosed C] [HasZeroObject C]

def zeroModule (A : Mon C) : Mod C A.X :=
  Mod.ZeroObjects.object A.X (0 : C) (isZero_zero C)

def carrierZeroIso (A : Mon C) (M : Mod C A.X) (hM : IsZero M.X) :
    M ≅ zeroModule A where
  hom := Mod.ZeroObjects.toZero A.X (0 : C) (isZero_zero C) M
  inv := Mod.ZeroObjects.fromZero A.X (0 : C) (isZero_zero C) M
  hom_inv_id := by
    apply Mod.hom_ext
    exact hM.isInitial.hom_ext _ _
  inv_hom_id := by
    apply Mod.hom_ext
    exact (isZero_zero C).isInitial.hom_ext _ _

example (A : Mon C) : HasZeroObject (Mod C A.X) :=
  Mod.ZeroObjects.hasZeroObject A.X (0 : C) (isZero_zero C)

example (A : Mon C) (M : Mod C A.X) (hM : IsZero M.X) : IsZero M :=
  (Mod.ZeroObjects.object_isZero A.X (0 : C) (isZero_zero C)).of_iso
    (carrierZeroIso A M hM)

end CategoryTheory.ModuleZeroObjectsTest
