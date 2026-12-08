/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.ComonSkewPrimitives

/-!
# Skew primitives modulo the point difference

The actual point difference is a canonical skew primitive. Its native
cokernel represents skew-primitive classes modulo this difference. The
universal quotient and its maps use native cokernel descent; no identification
with an extension group is asserted.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v

namespace CategoryTheory.ComonObj.SkewPrimitives

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasKernels C] [HasCokernels C] {A B D : C}
  [ComonObj A] [ComonObj B] [ComonObj D]

attribute [local instance] ComonObj.instTensorUnit

/-- Skew-primitive classes modulo the actual point difference. -/
abbrev normalized (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] : C :=
  cokernel (difference g h)

/-- The canonical projection to normalized skew-primitive classes. -/
def π (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] :
    object g h ⟶ normalized g h := cokernel.π (difference g h)

/-- The point difference has zero normalized class. -/
@[reassoc (attr := simp)]
theorem difference_π (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] :
    difference g h ≫ π g h = 0 := cokernel.condition _

/-- A map annihilating the point difference descends uniquely to normalized classes. -/
def desc (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h]
    {X : C} (a : object g h ⟶ X) (ha : difference g h ≫ a = 0) :
    normalized g h ⟶ X := cokernel.desc _ a ha

/-- The descended map has the prescribed value on every skew primitive. -/
@[reassoc (attr := simp)]
theorem π_desc (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h]
    {X : C} (a : object g h ⟶ X) (ha : difference g h ≫ a = 0) :
    π g h ≫ desc g h a ha = a := cokernel.π_desc _ _ _

/-- Projection detects equality of maps out of the normalized quotient. -/
theorem normalized_hom_ext (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h]
    {X : C} {a b : normalized g h ⟶ X} (hab : π g h ≫ a = π g h ≫ b) : a = b :=
  (cancel_epi (cokernel.π (difference g h))).mp hab

/-- A point-preserving comonoid map descends to normalized skew classes. -/
def normalizedMap (g h : 𝟙_ C ⟶ A) (g' h' : 𝟙_ C ⟶ B)
    [IsComonHom g] [IsComonHom h] [IsComonHom g'] [IsComonHom h']
    (f : A ⟶ B) [IsComonHom f] (hg : g ≫ f = g') (hh : h ≫ f = h') :
    normalized g h ⟶ normalized g' h' :=
  cokernel.map (difference g h) (difference g' h') (𝟙 (𝟙_ C))
    (map g h g' h' f hg hh) (by simpa using difference_map g h g' h' f hg hh)

/-- Normalized maps retain the original induced map on skew kernels. -/
@[reassoc (attr := simp)]
theorem π_normalizedMap (g h : 𝟙_ C ⟶ A) (g' h' : 𝟙_ C ⟶ B)
    [IsComonHom g] [IsComonHom h] [IsComonHom g'] [IsComonHom h']
    (f : A ⟶ B) [IsComonHom f] (hg : g ≫ f = g') (hh : h ≫ f = h') :
    π g h ≫ normalizedMap g h g' h' f hg hh = map g h g' h' f hg hh ≫ π g' h' :=
  cokernel.π_desc _ _ _

/-- Normalized descent preserves identity maps. -/
@[simp]
theorem normalizedMap_id (g h : 𝟙_ C ⟶ A) [IsComonHom g] [IsComonHom h] :
    normalizedMap g h g h (𝟙 A) (by simp) (by simp) = 𝟙 (normalized g h) := by
  apply normalized_hom_ext g h
  simp

/-- Normalized descent preserves composition of point-preserving maps. -/
theorem normalizedMap_comp (g h : 𝟙_ C ⟶ A) (g' h' : 𝟙_ C ⟶ B) (g'' h'' : 𝟙_ C ⟶ D)
    [IsComonHom g] [IsComonHom h] [IsComonHom g'] [IsComonHom h']
    [IsComonHom g''] [IsComonHom h'']
    (f : A ⟶ B) (k : B ⟶ D) [IsComonHom f] [IsComonHom k]
    (hg : g ≫ f = g') (hh : h ≫ f = h')
    (kg : g' ≫ k = g'') (kh : h' ≫ k = h'') :
    normalizedMap g h g' h' f hg hh ≫ normalizedMap g' h' g'' h'' k kg kh =
      normalizedMap g h g'' h'' (f ≫ k) (by rw [← Category.assoc, hg, kg])
        (by rw [← Category.assoc, hh, kh]) := by
  apply normalized_hom_ext g h
  rw [← Category.assoc, π_normalizedMap, Category.assoc, π_normalizedMap,
    ← Category.assoc, map_comp, π_normalizedMap]

end CategoryTheory.ComonObj.SkewPrimitives
