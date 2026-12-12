/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Homotopy pushouts of integer cochain complexes

For a span `Y ← X → Z`, the signed map `X → Y ⊞ Z` has components `f` and `-g`.
Its native mapping cone is the chain-level homotopy pushout. The two target maps agree
after composition with the source maps up to a specified homotopy. A pair of maps out
of `Y` and `Z`, together with a homotopy witnessing this relation, descends to the cone.

The category and morphism universes remain independent. Strict maps of spans induce
cone maps, and homotopy-commuting signed-span squares use the native cone construction.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (g : X ⟶ Z)

/-- The span map with the minus sign on its second component. -/
def signedSpanMap : X ⟶ Y ⊞ Z := biprod.lift f (-g)

@[reassoc (attr := simp)]
theorem signedSpanMap_fst : signedSpanMap f g ≫ biprod.fst = f := by
  simp [signedSpanMap]

@[reassoc (attr := simp)]
theorem signedSpanMap_snd : signedSpanMap f g ≫ biprod.snd = -g := by
  simp [signedSpanMap]

/-- The native cone of the signed span map. -/
abbrev obj : CochainComplex C ℤ := mappingCone (signedSpanMap f g)

/-- The map from the left target to the homotopy pushout. -/
def left : Y ⟶ obj f g := biprod.inl ≫ mappingCone.inr (signedSpanMap f g)

/-- The map from the right target to the homotopy pushout. -/
def right : Z ⟶ obj f g := biprod.inr ≫ mappingCone.inr (signedSpanMap f g)

/-- The source relation is the signed span map followed by the cone inclusion. -/
theorem signedSpanMap_inr :
    signedSpanMap f g ≫ mappingCone.inr (signedSpanMap f g) =
      f ≫ left f g - g ≫ right f g := by
  simp only [signedSpanMap, biprod.lift_eq, left, right, Preadditive.add_comp,
    Preadditive.neg_comp, Category.assoc, sub_eq_add_neg]

/-- The source maps agree up to the canonical cone homotopy. -/
def glueHomotopy : Homotopy (f ≫ left f g - g ≫ right f g) 0 :=
  (Homotopy.ofEq (signedSpanMap_inr f g).symm).trans
    (HomologicalComplex.homotopyCofiber.inrCompHomotopy
      (signedSpanMap f g) (fun j => ⟨j - 1, by simp⟩))

/-- Homotopy cocone data with a specified witness for the gluing relation. -/
structure Cocone (W : CochainComplex C ℤ) where
  left : Y ⟶ W
  right : Z ⟶ W
  homotopy : Homotopy (f ≫ left - g ≫ right) 0

namespace Cocone

variable {f g} {W : CochainComplex C ℤ} (s : Cocone f g W)

/-- The two target maps assembled as a biproduct map. -/
def targetMap : Y ⊞ Z ⟶ W := biprod.desc s.left s.right

theorem signedSpanMap_targetMap :
    signedSpanMap f g ≫ s.targetMap = f ≫ s.left - g ≫ s.right := by
  simp [signedSpanMap, targetMap, sub_eq_add_neg]

/-- The specified witness in the native cone's universal-map coordinates. -/
def targetHomotopy : Homotopy (signedSpanMap f g ≫ s.targetMap) 0 :=
  (Homotopy.ofEq s.signedSpanMap_targetMap).trans s.homotopy

/-- The descendant determined by the two target maps and their gluing homotopy. -/
def desc : obj f g ⟶ W :=
  HomologicalComplex.homotopyCofiber.desc (signedSpanMap f g)
    s.targetMap s.targetHomotopy

@[reassoc (attr := simp)]
theorem left_desc : left f g ≫ s.desc = s.left := by
  simp [left, desc, targetMap, Category.assoc]

@[reassoc (attr := simp)]
theorem right_desc : right f g ≫ s.desc = s.right := by
  simp [right, desc, targetMap, Category.assoc]

end Cocone

section Maps

variable {X' Y' Z' : CochainComplex C ℤ} (f' : X' ⟶ Y') (g' : X' ⟶ Z')
  (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
  (hf : f ≫ b = a ≫ f') (hg : g ≫ c = a ≫ g')

/-- The block map on the targets of a map of spans. -/
def targetMap : Y ⊞ Z ⟶ Y' ⊞ Z' := biprod.map b c

theorem signedSpanMap_targetMap :
    signedSpanMap f g ≫ targetMap b c = a ≫ signedSpanMap f' g' := by
  apply biprod.hom_ext
  · simpa [signedSpanMap, targetMap, Category.assoc] using hf
  · simpa [signedSpanMap, targetMap, Category.assoc] using congrArg Neg.neg hg

/-- The native cone map of a strict map of spans. -/
def map : obj f g ⟶ obj f' g' :=
  mappingCone.map (signedSpanMap f g) (signedSpanMap f' g') a (targetMap b c)
    (signedSpanMap_targetMap f g f' g' a b c hf hg)

@[reassoc (attr := simp)]
theorem inr_map :
    mappingCone.inr (signedSpanMap f g) ≫ map f g f' g' a b c hf hg =
      targetMap b c ≫ mappingCone.inr (signedSpanMap f' g') := by
  simpa only [map, mappingCone.map_eq_mapOfHomotopy] using
    mappingCone.triangleMapOfHomotopy_comm₂
      (Homotopy.ofEq (signedSpanMap_targetMap f g f' g' a b c hf hg))

@[reassoc (attr := simp)]
theorem left_map : left f g ≫ map f g f' g' a b c hf hg = b ≫ left f' g' := by
  simp [left, map, targetMap, mappingCone.map, Category.assoc]

@[reassoc (attr := simp)]
theorem right_map : right f g ≫ map f g f' g' a b c hf hg = c ≫ right f' g' := by
  simp [right, map, targetMap, mappingCone.map, Category.assoc]

/-- A homotopy-commuting signed-span square induces the native cone map. -/
def mapOfHomotopy
    (H : Homotopy (signedSpanMap f g ≫ targetMap b c)
      (a ≫ signedSpanMap f' g')) : obj f g ⟶ obj f' g' :=
  mappingCone.mapOfHomotopy H

end Maps

/-- The identity block map is the identity of the target biproduct. -/
@[simp]
theorem targetMap_id : targetMap (𝟙 Y) (𝟙 Z) = 𝟙 (Y ⊞ Z) := by
  apply biprod.hom_ext <;> simp [targetMap]

/-- The block map respects composition of the two target maps. -/
theorem targetMap_comp {Y' Z' Y'' Z'' : CochainComplex C ℤ}
    (b : Y ⟶ Y') (c : Z ⟶ Z') (b' : Y' ⟶ Y'') (c' : Z' ⟶ Z'') :
    targetMap (b ≫ b') (c ≫ c') = targetMap b c ≫ targetMap b' c' := by
  apply biprod.hom_ext <;> simp [targetMap, Category.assoc]

/-- The map of the identity span is the identity of its homotopy pushout. -/
theorem map_id : map f g f g (𝟙 X) (𝟙 Y) (𝟙 Z) (by simp) (by simp) = 𝟙 _ := by
  simpa only [map, targetMap_id] using mappingCone.map_id (signedSpanMap f g)

/-- Composition of strict span maps is the native composition of cone maps. -/
@[reassoc]
theorem map_comp {X' Y' Z' X'' Y'' Z'' : CochainComplex C ℤ}
    (f' : X' ⟶ Y') (g' : X' ⟶ Z') (f'' : X'' ⟶ Y'') (g'' : X'' ⟶ Z'')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = a ≫ g')
    (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (c' : Z' ⟶ Z'')
    (hf' : f' ≫ b' = a' ≫ f'') (hg' : g' ≫ c' = a' ≫ g'') :
    map f g f' g' a b c hf hg ≫ map f' g' f'' g'' a' b' c' hf' hg' =
      map f g f'' g'' (a ≫ a') (b ≫ b') (c ≫ c')
        (by rw [← Category.assoc, hf, Category.assoc, hf', ← Category.assoc])
        (by rw [← Category.assoc, hg, Category.assoc, hg', ← Category.assoc]) := by
  simpa only [map, targetMap_comp] using
    (mappingCone.map_comp (signedSpanMap f g) (signedSpanMap f' g')
      (signedSpanMap f'' g'') a (targetMap b c)
      (signedSpanMap_targetMap f g f' g' a b c hf hg) a' (targetMap b' c')
      (signedSpanMap_targetMap f' g' f'' g'' a' b' c' hf' hg')).symm

/-- The actual native cone triangle of the signed span. -/
abbrev triangle : CategoryTheory.Triangle (CochainComplex C ℤ) :=
  mappingCone.triangle (signedSpanMap f g)

variable [HasZeroObject C]

/-- The same triangle in the native homotopy category. -/
abbrev triangleh :
    CategoryTheory.Triangle (HomotopyCategory C (ComplexShape.up ℤ)) :=
  mappingCone.triangleh (signedSpanMap f g)

/-- The signed-span cone triangle is distinguished by the native cone criterion. -/
theorem triangleh_distinguished :
    triangleh f g ∈ distTriang
      (HomotopyCategory C (ComplexShape.up ℤ)) :=
  HomotopyCategory.mappingCone_triangleh_distinguished (signedSpanMap f g)

end CochainComplex.HomotopyPushout

