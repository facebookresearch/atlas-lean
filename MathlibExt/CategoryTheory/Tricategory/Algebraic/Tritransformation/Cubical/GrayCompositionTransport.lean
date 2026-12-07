/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Tritransformation.Cubical.GrayTensoratorIdentityTransport
import MathlibExt.CategoryTheory.Tricategory.Gray.ToTricategory

/-! # Equality transport of actual Gray tensor identity and compositor fields -/

noncomputable section

namespace CategoryTheory.Gurski.CubicalTritransformation

open Category Bicategory
open scoped GrayCategoryStruct

universe xT wT vT uT

variable {T : Type uT} [GrayCategory.{xT, wT, vT} T]

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

/-- The actual joint tensor identity comparison retains its given complete equality Iso. -/
theorem grayCompositionMapId_transport {a b c : T} (p : (a ⟶ b) × (b ⟶ c)) :
    IsEqualityTransport ((GrayCategory.compPseudofunctor a b c).mapId p) := by
  change IsEqualityTransport (eqToIso _)
  exact isEqualityTransport_eqToIso _

/-- The actual whole compositor is equality transport when its given crossing cell is. -/
theorem grayCompositionMapComp_transport {a b c : T}
    {p q r : (a ⟶ b) × (b ⟶ c)} (u : p ⟶ q) (v : q ⟶ r)
    (hγ : IsEqualityTransport (GrayCategory.tensorator v.1 u.2)) :
    IsEqualityTransport ((GrayCategory.compPseudofunctor a b c).mapComp u v) := by
  unfold GrayCategory.compPseudofunctor
  repeat first
    | apply isEqualityTransport_trans
    | apply isEqualityTransport_whiskerLeft
    | apply isEqualityTransport_whiskerRight
    | apply isEqualityTransport_symm
    | exact isEqualityTransport_associator _ _ _
    | exact isEqualityTransport_eqToIso _
    | exact hγ

/-- The actual unchanged right factor supplies the identity-right tensorator law. -/
theorem grayCompositionRightFixedMapComp_transport {a b c : T}
    {f f' f'' : a ⟶ b} (η : f ⟶ f') (ζ : f' ⟶ f'') (g : b ⟶ c) :
    IsEqualityTransport ((GrayCategory.compPseudofunctor a b c).mapComp
      (show (f, g) ⟶ (f', g) from (η, 𝟙 g))
      (show (f', g) ⟶ (f'', g) from (ζ, 𝟙 g))) :=
  grayCompositionMapComp_transport _ _ (grayTensoratorIdRight_transport ζ g)

/-- The same unchanged left factor supplies the actual identity-left tensorator law. -/
theorem grayCompositionLeftFixedMapComp_transport {a b c : T}
    (f : a ⟶ b) {g g' g'' : b ⟶ c} (η : g ⟶ g') (ζ : g' ⟶ g'') :
    IsEqualityTransport ((GrayCategory.compPseudofunctor a b c).mapComp
      (show (f, g) ⟶ (f, g') from (𝟙 f, η))
      (show (f, g') ⟶ (f, g'') from (𝟙 f, ζ))) :=
  grayCompositionMapComp_transport _ _ (grayTensoratorIdLeft_transport f η)

end CategoryTheory.Gurski.CubicalTritransformation
