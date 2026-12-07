/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.LocallyDiscrete
import MathlibExt.CategoryTheory.Tricategory.LocallyThreeDiscrete.Axioms
import MathlibExt.CategoryTheory.Tricategory.LocallyThreeDiscrete.Cells
import MathlibExt.CategoryTheory.Tricategory.LocallyThreeDiscrete.Data
import MathlibExt.CategoryTheory.Tricategory.LocallyThreeDiscrete.Struct
import MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.LocallyDiscreteTests
import MathlibExtTest.CategoryTheory.Tricategory.LocallyThreeDiscrete.AxiomsTests
import MathlibExtTest.CategoryTheory.Tricategory.LocallyThreeDiscrete.CellsTests
import MathlibExtTest.CategoryTheory.Tricategory.LocallyThreeDiscrete.DataTests
import MathlibExtTest.CategoryTheory.Tricategory.LocallyThreeDiscrete.StructTests

/-!
# Complete locally three-discrete elevation consumers

The four original layers of the canonical elevation of a bicategory to a tricategory with
equality 3-cells are imported together with the locally discrete pseudofunctor companion they
rest on, and with the four original clients of those layers and the companion's own client.

The elevation's `Source` and `SourceThreeThin` comparison layer is deliberately not part of this
interface, and neither is its `SourceIntegrity` client: that layer rests on a source-presentation
API that is not exported here. Everything this file consumes is the structural, data, cells and
axioms chain over an arbitrary bicategory, with the three bicategory universes independent and the
equality 3-cells in the native universe of Mathlib's wrapper.
-/

namespace CategoryTheory.LocallyThreeDiscreteImportIntegrity

universe w v u

/-! ## The locally discrete pseudofunctor companion -/

#check @CategoryTheory.Bicategory.isLocallyDiscreteProd
#check @CategoryTheory.Pseudofunctor.eq_of_toPrelaxFunctor_eq_of_isLocallyDiscrete
#check @CategoryTheory.Functor.toLocallyDiscretePseudofunctor₂
#check @CategoryTheory.Functor.toLocallyDiscretePseudofunctor₂_obj
#check @CategoryTheory.Functor.toLocallyDiscretePseudofunctor₂_map
#check @CategoryTheory.Functor.toLocallyDiscretePseudofunctor₂_eq_prod_comp
#check @CategoryTheory.Functor.toLocallyDiscretePseudofunctor₃
#check @CategoryTheory.Functor.toLocallyDiscretePseudofunctor₃_obj
#check @CategoryTheory.Functor.toPseudofunctor_id
#check @CategoryTheory.Functor.toPseudofunctor_comp
#check @CategoryTheory.Functor.toPseudofunctor_comp_obj
#check @CategoryTheory.Functor.toPseudofunctor_comp_map
#check @CategoryTheory.Functor.locallyDiscreteProd
#check @CategoryTheory.Functor.locallyDiscreteProd_obj
#check @CategoryTheory.Functor.locallyDiscreteProd_map
#check @CategoryTheory.Functor.locallyDiscreteProd₃
#check @CategoryTheory.NatTrans.toLocallyDiscreteStrongTrans
#check @CategoryTheory.NatTrans.toLocallyDiscreteStrongTrans_app
#check @CategoryTheory.NatTrans.toLocallyDiscreteStrongTrans₂
#check @CategoryTheory.NatTrans.toLocallyDiscreteStrongTrans₂_app
#check @CategoryTheory.NatIso.toLocallyDiscreteEquivalence
#check @CategoryTheory.NatIso.toLocallyDiscreteEquivalence_hom
#check @CategoryTheory.NatIso.toLocallyDiscreteEquivalence_inv
#check @CategoryTheory.NatIso.toLocallyDiscreteEquivalence₂
#check @CategoryTheory.NatIso.toLocallyDiscreteEquivalence₂_hom
#check @CategoryTheory.NatIso.toLocallyDiscreteEquivalence₂_inv
#check @CategoryTheory.NatIso.toLocallyDiscreteEquivalence₃
#check @CategoryTheory.NatIso.toLocallyDiscreteEquivalence₃_hom
#check @CategoryTheory.NatIso.toLocallyDiscreteEquivalence₃_inv

/-! ## The structural layer -/

#check @CategoryTheory.LocallyThreeDiscrete
#check @CategoryTheory.LocallyThreeDiscrete.mk_as
#check @CategoryTheory.LocallyThreeDiscrete.locallyThreeDiscreteEquiv
#check @CategoryTheory.LocallyThreeDiscrete.quiver
#check @CategoryTheory.LocallyThreeDiscrete.horizontalCompFunctor
#check @CategoryTheory.LocallyThreeDiscrete.compPseudofunctor
#check @CategoryTheory.LocallyThreeDiscrete.tricategoryStruct
#check @CategoryTheory.LocallyThreeDiscrete.homLocallyDiscrete
#check @CategoryTheory.LocallyThreeDiscrete.hom_eq
#check @CategoryTheory.LocallyThreeDiscrete.id_as
#check @CategoryTheory.LocallyThreeDiscrete.comp_obj
#check @CategoryTheory.LocallyThreeDiscrete.comp_map
#check @CategoryTheory.LocallyThreeDiscrete.comp_as
#check @CategoryTheory.LocallyThreeDiscrete.twoCell_comp_as
#check @CategoryTheory.LocallyThreeDiscrete.twoCell_id_as
#check @CategoryTheory.LocallyThreeDiscrete.whiskerRight₂_as
#check @CategoryTheory.LocallyThreeDiscrete.whiskerLeft₂_as

/-! ## Associator, unitors and their components -/

#check @CategoryTheory.LocallyThreeDiscrete.associatorEquivalence
#check @CategoryTheory.LocallyThreeDiscrete.leftUnitorEquivalence
#check @CategoryTheory.LocallyThreeDiscrete.rightUnitorEquivalence
#check @CategoryTheory.LocallyThreeDiscrete.tricategoryData
#check @CategoryTheory.LocallyThreeDiscrete.associator_hom_app
#check @CategoryTheory.LocallyThreeDiscrete.associatorInverseComponent
#check @CategoryTheory.LocallyThreeDiscrete.associator_inv_app
#check @CategoryTheory.LocallyThreeDiscrete.leftUnitor_hom_app
#check @CategoryTheory.LocallyThreeDiscrete.leftUnitor_inv_app
#check @CategoryTheory.LocallyThreeDiscrete.rightUnitor_hom_app
#check @CategoryTheory.LocallyThreeDiscrete.rightUnitor_inv_app

/-! ## Pentagonator, unitor modifications and the tricategory axioms -/

#check @CategoryTheory.LocallyThreeDiscrete.pentagonator_eq
#check @CategoryTheory.LocallyThreeDiscrete.unitor_eq
#check @CategoryTheory.LocallyThreeDiscrete.leftUnitorComp_eq
#check @CategoryTheory.LocallyThreeDiscrete.rightUnitorComp_eq
#check @CategoryTheory.LocallyThreeDiscrete.tricategoryCells
#check @CategoryTheory.LocallyThreeDiscrete.pentagonator_hom
#check @CategoryTheory.LocallyThreeDiscrete.unitor_hom
#check @CategoryTheory.LocallyThreeDiscrete.leftUnitorComp_hom
#check @CategoryTheory.LocallyThreeDiscrete.rightUnitorComp_hom
#check @CategoryTheory.LocallyThreeDiscrete.tricategory
#check @CategoryTheory.LocallyThreeDiscrete.hom_isLocallyDiscrete
#check @CategoryTheory.LocallyThreeDiscrete.twoCellHom_isDiscrete
#check @CategoryTheory.LocallyThreeDiscrete.threeCell_subsingleton
#check @CategoryTheory.LocallyThreeDiscrete.threeCell_eq

/-! ## The four layers are available to a generic client at once -/

variable (B : Type u) [Bicategory.{w, v} B]

example : TricategoryStruct.{w, w, v, u} (LocallyThreeDiscrete B) :=
  inferInstance

example : TricategoryData.{w, w, v, u} (LocallyThreeDiscrete B) :=
  inferInstance

example : TricategoryCells.{w, w, v, u} (LocallyThreeDiscrete B) :=
  inferInstance

example : Tricategory.{w, w, v, u} (LocallyThreeDiscrete B) :=
  inferInstance

example (a b : LocallyThreeDiscrete B) : Bicategory.{w, w} (a ⟶ b) :=
  inferInstance

example (a b : LocallyThreeDiscrete B) : Bicategory.IsLocallyDiscrete (a ⟶ b) :=
  LocallyThreeDiscrete.hom_isLocallyDiscrete a b

example {a b : LocallyThreeDiscrete B} {f g : a ⟶ b}
    {η θ : f ⟶ g} (Γ Δ : η ⟶ θ) : Γ = Δ :=
  LocallyThreeDiscrete.threeCell_eq Γ Δ

end CategoryTheory.LocallyThreeDiscreteImportIntegrity
