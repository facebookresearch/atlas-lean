/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.FamilyMap
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# A family sum as the image of its actual coproduct map

The coproduct map is constructed from the original arrows. Its image is the
subobject supremum, with explicit source-to-image and image-to-ambient maps.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]
  [∀ A : C, CompleteSemilatticeSup (Subobject A)]
variable {ι : Type w} {X : C} (E : ι → C) (a : ∀ i, E i ⟶ X)
  [∀ i, Mono (a i)] [HasCoproduct E]

private lemma sum_le_iSup (i : ι) : mk (a i) ≤ ⨆ k, mk (a k) :=
  Subobject.le_sSup (Set.range (fun i => mk (a i))) (mk (a i)) ⟨i, rfl⟩

private lemma sum_iSup_le (V : Subobject X) (h : ∀ i, mk (a i) ≤ V) :
    (⨆ i, mk (a i)) ≤ V :=
  Subobject.sSup_le (Set.range (fun i => mk (a i))) V (by rintro W ⟨i, rfl⟩; exact h i)

def familySumMap : (∐ E) ⟶ X := Sigma.desc a
abbrev arrowSum : Subobject X := ⨆ i, mk (a i)

lemma image_familySumMap_eq : imageSubobject (familySumMap E a) = arrowSum E a := by
  apply le_antisymm
  · let S := arrowSum E a
    let f : ∀ i, E i ⟶ (S : C) := fun i =>
      (underlyingIso (a i)).inv ≫ ofLE _ _ (sum_le_iSup E a i)
    have hf : Sigma.desc f ≫ S.arrow = familySumMap E a := by
      apply Sigma.hom_ext
      intro i
      simp only [Sigma.ι_desc_assoc, f, Category.assoc, ofLE_arrow, underlyingIso_arrow,
        familySumMap, Sigma.ι_desc]
    let M : MonoFactorisation (familySumMap E a) :=
      { I := S, m := S.arrow, e := Sigma.desc f, fac := hf }
    exact mk_le_mk_of_comm (image.lift (familySumMap E a) M)
      (image.lift_fac (familySumMap E a) M)
  · apply sum_iSup_le E a
    intro i
    let f : E i ⟶ image (familySumMap E a) := Sigma.ι E i ≫ factorThruImage (familySumMap E a)
    have hf : f ≫ image.ι (familySumMap E a) = a i := by
      simp only [f, Category.assoc, image.fac, familySumMap, Sigma.ι_desc]
    exact mk_le_mk_of_comm f hf

/-- The actual image-object chart, with no selected sum object supplied as input. -/
def arrowSumIsoImage : (arrowSum E a : C) ≅ image (familySumMap E a) :=
  eqToIso (congrArg (fun U : Subobject X => (U : C)) (image_familySumMap_eq E a).symm) ≪≫
    imageSubobjectIso (familySumMap E a)

@[reassoc]
lemma arrowSumIsoImage_arrow :
    (arrowSumIsoImage E a).hom ≫ image.ι (familySumMap E a) = (arrowSum E a).arrow := by
  rw [arrowSumIsoImage, Iso.trans_hom, Category.assoc, imageSubobject_arrow]
  exact arrow_congr _ _ (image_familySumMap_eq E a).symm

end CategoryTheory.Subobject
