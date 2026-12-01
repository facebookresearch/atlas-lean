/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentMappingCube
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentOpenBox

/-!
# Splitting cube coordinates and filling upper boxes

For any coordinate set I and j : I, explicit splitting and assembly identify the cube with the
product of its remaining-coordinate cube and Δ[1]. For a subcomplex A of that remaining cube,
the upper-box inclusion is anodyne. A map from this box to a Kan complex extends to the entire
cube.
-/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.CubeBoxes
open MappingCube
variable {I : Type u} (j : I)

/-- The coordinates i : I with i ≠ j. -/
abbrev Remaining := {i : I // i ≠ j}

/-- Separate the j-coordinate from the cube indexed by I. -/
def splitHom : cube I ⟶ cube (Remaining j) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (Limits.Pi.lift (fun i : Remaining j => Limits.Pi.π (fun _ : I => (Δ[1] : SSet.{u})) i.val))
    (Limits.Pi.π (fun _ : I => (Δ[1] : SSet.{u})) j)

/-- Assemble the remaining-coordinate cube and distinguished interval into the I-cube. -/
def assembleHom : cube (Remaining j) ⊗ Δ[1] ⟶ cube I := by
  classical
  exact Limits.Pi.lift (fun i : I => if hi : i = j then
    CartesianMonoidalCategory.snd _ _ else
      CartesianMonoidalCategory.fst _ _ ≫ Limits.Pi.π (fun _ : Remaining j =>
        (Δ[1] : SSet.{u})) ⟨i, hi⟩)

/-- The j-projection after assembly is the interval projection. -/
theorem assembleHom_self :
    assembleHom j ≫ Limits.Pi.π (fun _ : I => (Δ[1] : SSet.{u})) j =
      CartesianMonoidalCategory.snd _ _ := by
  classical
  simp [assembleHom]

/-- For i ≠ j, the i-projection after assembly is its remaining-coordinate projection. -/
theorem assembleHom_other (i : Remaining j) :
    assembleHom j ≫ Limits.Pi.π (fun _ : I => (Δ[1] : SSet.{u})) i.val =
      CartesianMonoidalCategory.fst _ _ ≫ Limits.Pi.π (fun _ : Remaining j =>
        (Δ[1] : SSet.{u})) i := by
  classical
  simp [assembleHom, i.property]

/-- Coordinate splitting is an isomorphism cube I ≅ cube (Remaining j) ⊗ Δ[1]. -/
def splitIso : cube I ≅ cube (Remaining j) ⊗ Δ[1] where
  hom := splitHom j
  inv := assembleHom j
  hom_inv_id := by
    classical
    apply Limits.Pi.hom_ext
    intro i
    by_cases hi : i = j
    · subst i
      simp only [Category.assoc, assembleHom_self, splitHom,
        CartesianMonoidalCategory.lift_snd, Category.id_comp]
    · have ho := assembleHom_other j (⟨i, hi⟩ : Remaining j)
      rw [Category.assoc, ho, ← Category.assoc]
      simp only [splitHom, CartesianMonoidalCategory.lift_fst, Limits.Pi.lift_comp_π,
        Category.id_comp]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, splitHom, CartesianMonoidalCategory.lift_fst]
      apply Limits.Pi.hom_ext
      intro i
      simp only [Category.assoc, Limits.Pi.lift_comp_π, assembleHom_other, Category.id_comp]
    · simp only [Category.assoc, splitHom, CartesianMonoidalCategory.lift_snd, assembleHom_self,
        Category.id_comp]

/-- The upper open box over a subcomplex A of the remaining-coordinate cube. -/
abbrev boxDomain (A : (cube (Remaining j)).Subcomplex) : SSet.{u} := OpenBox.upper A

/-- Include the upper box in the cube using the inverse coordinate-splitting map. -/
def boxι (A : (cube (Remaining j)).Subcomplex) : boxDomain j A ⟶ cube I :=
  (OpenBox.upper A).ι ≫ (splitIso j).inv

/-- For every subcomplex A, its distinguished-coordinate upper-box inclusion is anodyne. -/
theorem boxι_anodyne (A : (cube (Remaining j)).Subcomplex) : SSet.anodyneExtensions (boxι j A) :=
  MorphismProperty.comp_mem SSet.anodyneExtensions _ _ (OpenBox.upper_anodyne A)
    (SSet.anodyneExtensions.of_isIso _)

/-- Every upper-box map to a Kan complex extends to cube I with the prescribed restriction. -/
theorem exists_fill {Y : SSet.{u}} [SSet.KanComplex Y]
    (A : (cube (Remaining j)).Subcomplex) (f : boxDomain j A ⟶ Y) :
    ∃ g : cube I ⟶ Y, boxι j A ≫ g = f := by
  refine ⟨(splitIso j).hom ≫ OpenBox.fill A f, ?_⟩
  change ((OpenBox.upper A).ι ≫ (splitIso j).inv) ≫ ((splitIso j).hom ≫ OpenBox.fill A f) = f
  rw [Category.assoc, ← Category.assoc (splitIso j).inv (splitIso j).hom,
    Iso.inv_hom_id, Category.id_comp, OpenBox.fill_restrict]

end CategoryTheory.CoherentRealization.CubeBoxes
