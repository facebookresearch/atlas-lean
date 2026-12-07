/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Tricategory.Unitor.NaturalityTail

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.TricategoryStruct CategoryTheory.TricategoryData
open scoped Pseudofunctor.StrongTrans

namespace MathlibExtTest.Tricategory.UnitorNaturality

universe x w v u

variable {B : Type u} [TricategoryData.{x, w, v, u} B]
  {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
  (u₁ : f ⟶ f') (u₂ : g ⟶ g')

example : (unitSrcNatIso u₁ u₂).hom = unitSrcNat u₁ u₂ :=
  unitSrcNatIso_hom u₁ u₂

example : unitSrcNatIso u₁ u₂ =
    hcompIso (unitSrcNatTailIso u₁ u₂) (squareTensorRight (rUnitInvNat u₁) u₂) :=
  unitSrcNatIso_eq_tail u₁ u₂

example
    (V : (f ≫ (𝟙 b)) ≫ g ⟶ (f' ≫ (𝟙 b)) ≫ g')
    (W : f ≫ ((𝟙 b) ≫ g) ⟶ f' ≫ ((𝟙 b) ≫ g'))
    (P₂ : (f ≫ (𝟙 b)) ≫ g ⟶ f ≫ ((𝟙 b) ≫ g))
    (Q₂ : (f' ≫ (𝟙 b)) ≫ g' ⟶ f' ≫ ((𝟙 b) ≫ g'))
    (P₃ : f ≫ ((𝟙 b) ≫ g) ⟶ f ≫ g)
    (Q₃ : f' ≫ ((𝟙 b) ≫ g') ⟶ f' ≫ g')
    (Sq₂ : V ≫ Q₂ ≅ P₂ ≫ W)
    (Sq₃ : W ≫ Q₃ ≅ P₃ ≫ (u₁ ⊗ₜ u₂))
    (hV : ((unitR a b).map u₁ ⊗ₜ u₂) = V)
    (hW : (u₁ ⊗ₜ (unitL b c).map u₂) = W)
    (hp₂ : assoc₂ f (𝟙 b) g = P₂)
    (hq₂ : assoc₂ f' (𝟙 b) g' = Q₂)
    (hp₃ : (f ◁ₜ lUnit₂ g) = P₃)
    (hq₃ : (f' ◁ₜ lUnit₂ g') = Q₃)
    (hSq₂ : HEq (assocNat u₁ (𝟙 (𝟙 b)) u₂) Sq₂)
    (hSq₃ : HEq (squareTensorLeft u₁ (lUnitNat u₂)) Sq₃) :
    HEq (unitSrcNatTailIso u₁ u₂) (hcompIso Sq₃ Sq₂) :=
  unitSrcNatTailIso_heq_of_readbacks u₁ u₂ V W P₂ Q₂ P₃ Q₃ Sq₂ Sq₃
    hV hW hp₂ hq₂ hp₃ hq₃ hSq₂ hSq₃

#print axioms CategoryTheory.TricategoryData.unitSrcNatIso_hom
#print axioms CategoryTheory.TricategoryData.unitSrcNatTailIso_heq_of_readbacks

end MathlibExtTest.Tricategory.UnitorNaturality
