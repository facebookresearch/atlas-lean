/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseAssociator
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseUnits

@[expose] public section

/-!
# The genuine pseudofunctor of the SAME specified native local inverse

The original object section and actual local equivalence inverses
remain literal. All comparison Isos, both naturality laws, units and
associator equation have been derived from the original forward
pseudofunctor and local counits. No coherence outcome is an input.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor.SpecifiedLocalInverse

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F : B ⥤ᵖ C} (D : F.SpecifiedLocalInverse)

/-- The genuine inverse pseudofunctor retains the SAME specified original object and Hom inverse data. -/
def pseudofunctor : C ⥤ᵖ B := by
  let O : C ⥤ᵒᵖᴸ B :=
    { toPrelaxFunctor := D.prelax
      mapId := fun a => (D.mapId a).hom
      mapComp := fun f g => (D.mapComp f g).hom
      mapComp_naturality_left := fun α g => D.mapComp_naturality_left α g
      mapComp_naturality_right := fun {_a _b _c} f {_g _g'} α => D.mapComp_naturality_right f α
      map₂_associator := fun f g h => D.associator f g h
      map₂_leftUnitor := fun f => D.left_unit f
      map₂_rightUnitor := fun f => D.right_unit f }
  exact Pseudofunctor.mkOfOplax O
    { mapIdIso := D.mapId
      mapCompIso := D.mapComp
      mapIdIso_hom := by intro _a; rfl
      mapCompIso_hom := by intro _a _b _c f g; rfl }

/-- The entire prelax carrier is literally the SAME specified object and actual native Hom inverse. -/
theorem pseudofunctor_carrier : D.pseudofunctor.toPrelaxFunctor = D.prelax := rfl

/-- Its actual unitor is the SAME fully faithful lift of the original forward unitor/local counit word. -/
theorem pseudofunctor_mapId (a : C) : D.pseudofunctor.mapId a = D.mapId a := rfl

/-- Its actual compositor is the SAME full lift of the original forward compositor/local counit word. -/
theorem pseudofunctor_mapComp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    D.pseudofunctor.mapComp f g = D.mapComp f g := rfl

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
