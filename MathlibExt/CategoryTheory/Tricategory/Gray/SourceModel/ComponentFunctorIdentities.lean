/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Tricategory.Gray.ToTricategory
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityOfStrongTrans

/-!
# Full original component composition and unit-insertion identities

The actual native associator and unitors have their specified equality
components and naturality Isos. Their original coherence laws identify
the complete underlying pseudofunctors, including both comparison fields.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.GrayCategory

open Category Bicategory TricategoryStruct

universe x w v u

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

variable {T : Type u} [GrayCategory.{x, w, v} T]

/-- The actual two complete associativity functors of the component model agree. -/
theorem native_compL_eq_compR (a b c d : T) :
    letI : TricategoryStruct.{x, w, v, u} T := toTricategoryStruct T
    TricategoryStruct.compL a b c d = TricategoryStruct.compR a b c d := by
  let : TricategoryStruct.{x, w, v, u} T := toTricategoryStruct T
  apply Pseudofunctor.eq_of_equality_strong_trans (associatorHom a b c d)
  · funext X
    exact Category.assoc X.1 X.2.1 X.2.2
  · intro X
    exact eqToHom_heq_id_dom _ _ (Category.assoc X.1 X.2.1 X.2.2)
  · intro X Y f
    change IsEqualityTransport (eqToIso _)
    exact isEqualityTransport_eqToIso _

/-- The complete actual left insertion is the full identity pseudofunctor. -/
theorem native_unitL_eq_id (a b : T) :
    letI : TricategoryStruct.{x, w, v, u} T := toTricategoryStruct T
    TricategoryStruct.unitL a b = Pseudofunctor.id (a ⟶ b) := by
  let : TricategoryStruct.{x, w, v, u} T := toTricategoryStruct T
  apply Pseudofunctor.eq_of_equality_strong_trans (leftUnitorHom a b)
  · funext X
    exact Category.id_comp X
  · intro X
    exact eqToHom_heq_id_dom _ _ (Category.id_comp X)
  · intro X Y f
    change IsEqualityTransport (eqToIso _)
    exact isEqualityTransport_eqToIso _

/-- The complete actual right insertion is the full identity pseudofunctor. -/
theorem native_unitR_eq_id (a b : T) :
    letI : TricategoryStruct.{x, w, v, u} T := toTricategoryStruct T
    TricategoryStruct.unitR a b = Pseudofunctor.id (a ⟶ b) := by
  let : TricategoryStruct.{x, w, v, u} T := toTricategoryStruct T
  apply Pseudofunctor.eq_of_equality_strong_trans (rightUnitorHom a b)
  · funext X
    exact Category.comp_id X
  · intro X
    exact eqToHom_heq_id_dom _ _ (Category.comp_id X)
  · intro X Y f
    change IsEqualityTransport (eqToIso _)
    exact isEqualityTransport_eqToIso _

end CategoryTheory.GrayCategory

#print axioms CategoryTheory.GrayCategory.native_compL_eq_compR
#print axioms CategoryTheory.GrayCategory.native_unitL_eq_id
#print axioms CategoryTheory.GrayCategory.native_unitR_eq_id
