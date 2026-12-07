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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.Section
public import MathlibExt.CategoryTheory.Tricategory.Adjunction

/-!
# Native whiskering and mapped adjunctions

Mapping through precomposition or postcomposition equals native adjunction
whiskering, with the full actual unit and counit retained.
-/

@[expose] public section

namespace CategoryTheory.TricategoryStruct

open Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe x w v u

variable {T : Type u} [instT : TricategoryStruct.{x, w, v, u} T]
variable {a b c : T}

/-- The complete postcomposition-mapped adjunction is native right whiskering. -/
theorem postComp_mapAdjunction {P Q : a ⟶ b} {p : P ⟶ Q} {q : Q ⟶ P}
    (adj : p ⊣ q) (h : b ⟶ c) :
    (TricategoryStruct.postComp a h).mapAdjunction adj = adjWhiskerRight adj h := by
  let S : (a ⟶ b) ⥤ᵖ ((a ⟶ b) × (b ⟶ c)) :=
    (Bicategory.Prod.sectL (a ⟶ b) h).toPseudofunctor
  let C : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) := comp'
  change (S.comp C).mapAdjunction adj =
    C.mapAdjunction (Bicategory.Adjunction.prodAdj adj (Bicategory.Adjunction.id h))
  exact (Pseudofunctor.mapAdjunction_comp S C adj).trans
    (congrArg (fun d => C.mapAdjunction d) (Pseudofunctor.mapAdjunction_sectL adj h))

/-- The complete precomposition-mapped adjunction is native left whiskering. -/
theorem preComp_mapAdjunction (h : a ⟶ b)
    {P Q : b ⟶ c} {p : P ⟶ Q} {q : Q ⟶ P} (adj : p ⊣ q) :
    (TricategoryStruct.preComp h c).mapAdjunction adj = adjWhiskerLeft h adj := by
  let S : (b ⟶ c) ⥤ᵖ ((a ⟶ b) × (b ⟶ c)) :=
    (Bicategory.Prod.sectR h (b ⟶ c)).toPseudofunctor
  let C : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (a ⟶ c) := comp'
  change (S.comp C).mapAdjunction adj =
    C.mapAdjunction (Bicategory.Adjunction.prodAdj (Bicategory.Adjunction.id h) adj)
  exact (Pseudofunctor.mapAdjunction_comp S C adj).trans
    (congrArg (fun d => C.mapAdjunction d) (Pseudofunctor.mapAdjunction_sectR h adj))

end CategoryTheory.TricategoryStruct
