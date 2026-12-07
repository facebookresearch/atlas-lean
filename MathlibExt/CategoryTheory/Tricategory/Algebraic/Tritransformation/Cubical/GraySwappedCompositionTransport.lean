/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.PFComposition
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Tritransformation.Cubical.GrayCompositionTransport
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.LeftSectionImages

/-! # The actual Gray composition after the complete strict product swap -/

noncomputable section

namespace CategoryTheory.Gurski.CubicalTritransformation

open Category Bicategory Pseudofunctor
open scoped GrayCategoryStruct

universe x w v u

variable {T : Type u} [GrayCategory.{x, w, v} T]

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

/-- The actual swapped identity comparison keeps the swap and tensor mapId comparisons. -/
theorem graySwappedCompositionMapId_transport {a b c : T} (p : (b ⟶ c) × (a ⟶ b)) :
    IsEqualityTransport (((Bicategory.Prod.swap (b ⟶ c) (a ⟶ b)).toPseudofunctor.comp
      (GrayCategory.compPseudofunctor a b c)).mapId p) := by
  apply isEqualityTransport_compMapId
  · rw [(Bicategory.Prod.swap (b ⟶ c) (a ⟶ b)).mapId_eq_eqToIso]
    exact isEqualityTransport_eqToIso _
  · exact grayCompositionMapId_transport _

/-- The whole swapped compositor retains the actual original tensorator at both arbitrary cells. -/
theorem graySwappedCompositionMapComp_transport {a b c : T}
    {p q r : (b ⟶ c) × (a ⟶ b)} (α : p ⟶ q) (β : q ⟶ r)
    (hγ : IsEqualityTransport (GrayCategory.tensorator β.2 α.1)) :
    IsEqualityTransport (((Bicategory.Prod.swap (b ⟶ c) (a ⟶ b)).toPseudofunctor.comp
      (GrayCategory.compPseudofunctor a b c)).mapComp α β) := by
  apply isEqualityTransport_compMapComp
  · rw [(Bicategory.Prod.swap (b ⟶ c) (a ⟶ b)).mapComp_eq_eqToIso]
    exact isEqualityTransport_eqToIso _
  · exact grayCompositionMapComp_transport _ _ hγ

end CategoryTheory.Gurski.CubicalTritransformation
