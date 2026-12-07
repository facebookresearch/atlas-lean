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

public import MathlibExt.CategoryTheory.Tricategory.Unitor.Naturality

/-!
# Factoring the existing unit source naturality paste

The associator and left-unitor faces are first pasted at an arbitrary native
tricategory Data receiver. Their comparison can then be transported before
the remaining right-unitor face is attached. All original unit, associator,
and naturality cells are retained. No coherence modification or law is needed.
-/

@[expose] public section

namespace CategoryTheory.TricategoryData

open Bicategory TricategoryStruct
open scoped Pseudofunctor.StrongTrans

universe x w v u

variable {B : Type u} [N : TricategoryData.{x, w, v, u} B]
  {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}

/-- The actual associator and left-unitor faces of the unit source paste. -/
def unitSrcNatTailIso (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    ((unitR a b).map u₁ ⊗ₜ u₂) ≫
        (assoc₂ f' (𝟙 b) g' ≫ (f' ◁ₜ lUnit₂ g')) ≅
      (assoc₂ f (𝟙 b) g ≫ (f ◁ₜ lUnit₂ g)) ≫ (u₁ ⊗ₜ u₂) :=
  hcompIso (squareTensorLeft u₁ (lUnitNat u₂)) (assocNat u₁ (𝟙 (𝟙 b)) u₂)

/-- Attach the actual right-unitor face to the factored unit source paste. -/
theorem unitSrcNatIso_eq_tail (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    unitSrcNatIso u₁ u₂ =
      hcompIso (unitSrcNatTailIso u₁ u₂) (squareTensorRight (rUnitInvNat u₁) u₂) :=
  rfl

/-- Compare the whole two-face tail after identifying its actual vector and
  component endpoints. The hypotheses compare stored faces, rather than
  assuming a unit modification equation. -/
theorem unitSrcNatTailIso_heq_of_readbacks
    (u₁ : f ⟶ f') (u₂ : g ⟶ g')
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
    HEq (unitSrcNatTailIso u₁ u₂) (hcompIso Sq₃ Sq₂) := by
  subst hV
  subst hW
  subst hp₂
  subst hq₂
  subst hp₃
  subst hq₃
  cases hSq₂
  cases hSq₃
  rfl

end CategoryTheory.TricategoryData
