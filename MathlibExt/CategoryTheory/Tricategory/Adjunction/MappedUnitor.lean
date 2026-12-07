/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.ChoiceTransport
public import MathlibExt.CategoryTheory.Tricategory.Adjunction.Whiskering
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.UnderlyingGraph

/-!
# The actual mapped inverse-right-unitor adjunction

The opposite of the adjunction-preserving right-unitor image has precisely
the native right-whiskered inverse-right-unitor adjunction, including both
chosen caps. Three objects are arbitrary; the original inverse-pair prefix
is a specialization, not an additional compatibility assumption.

No equality with a complete externally selected higher paste is asserted.
-/

@[expose] public section

namespace CategoryTheory.TricategoryData

open Bicategory Pseudofunctor TricategoryStruct
open scoped Pseudofunctor.StrongTrans

universe xN wN vN uN

variable {T : Type uN} [instT : TricategoryData.{xN, wN, vN, uN} T]
variable {a b c : T}

/-- The mapped opposite point right-unitor adjunction is the actual native
right-whiskered inverse-right-unitor adjunction, with its selected caps. -/
theorem postComp_rUnitEquiv_symm'_toAdjunction (v : a ⟶ b) (u : b ⟶ c) :
    ((TricategoryStruct.postComp a u).mapEquivalenceViaAdjunction
      (TricategoryData.rUnitEquiv v)).symm'.toAdjunction =
        TricategoryStruct.adjWhiskerRight (TricategoryData.adjRUnitInv v) u := by
  let R : (a ⟶ b) ⥤ᵖ (a ⟶ c) :=
    @TricategoryStruct.postComp T instT.toTricategoryStruct a b c u
  let E : (v ≫ 𝟙 b) ≌ v := TricategoryData.rUnitEquiv v
  let rightEquiv := TricategoryData.rightUnitor (B := T) (a := a) (b := b)
  -- This projection is dependent. Transport through HEq before fixing its arrows.
  have toAdjunction_heq
      {C : Type vN} [Bicategory.{xN, wN} C] {s t : C}
      {e d : s ≌ t} (h : e = d) :
      HEq e.toAdjunction d.toAdjunction := by
    cases h
    rfl
  have pointAdj : E.symm'.toAdjunction = TricategoryData.adjRUnitInv v := by
    change ((Bicategory.Equivalence.appEquiv rightEquiv v).symm').toAdjunction =
      (Bicategory.Equivalence.appEquiv rightEquiv.symm' v).toAdjunction
    exact eq_of_heq
      (toAdjunction_heq
        (Bicategory.Equivalence.appEquiv_symm' rightEquiv v).symm)
  change ((R.mapEquivalenceViaAdjunction E).symm').toAdjunction =
    TricategoryStruct.adjWhiskerRight (TricategoryData.adjRUnitInv v) u
  have mappedOpposite :
      ((R.mapEquivalenceViaAdjunction E).symm').toAdjunction =
        (R.mapEquivalenceViaAdjunction E.symm').toAdjunction :=
    eq_of_heq
      (toAdjunction_heq
        (Pseudofunctor.mapEquivalenceViaAdjunction_symm' R E).symm)
  have mappedAdjunction :
      (R.mapEquivalenceViaAdjunction E.symm').toAdjunction =
        R.mapAdjunction E.symm'.toAdjunction :=
    Pseudofunctor.mapEquivalenceViaAdjunction_toAdjunction R E.symm'
  have mappedPoint :
      R.mapAdjunction E.symm'.toAdjunction =
        R.mapAdjunction (TricategoryData.adjRUnitInv v) :=
    congrArg
      (fun d : TricategoryData.rUnit₂Inv v ⊣ TricategoryData.rUnit₂ v =>
        R.mapAdjunction d) pointAdj
  have nativeWhiskering :
      R.mapAdjunction (TricategoryData.adjRUnitInv v) =
        TricategoryStruct.adjWhiskerRight (TricategoryData.adjRUnitInv v) u :=
    TricategoryStruct.postComp_mapAdjunction
      (instT := instT.toTricategoryStruct) (TricategoryData.adjRUnitInv v) u
  exact Eq.trans mappedOpposite
    (Eq.trans mappedAdjunction (Eq.trans mappedPoint nativeWhiskering))


end CategoryTheory.TricategoryData
