/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSuccessorProduct

/-!
# The original sequential limit-one cokernel after a successor reindexing

Dropping the first coordinate gives the forward cokernel map. Its inverse
prepends zero. The first-coordinate correction vanishes in the original
cokernel because the Roos difference is the identity on that coordinate.
Both projection formulas and coefficient naturality use the existing
`sequentialLimOne` object and its original quotient map.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCountableProducts C] [HasCokernels C] (A : ℕᵒᵖ ⥤ C)

/-- The actual first-coordinate inclusion is killed in the original cokernel. -/
@[reassoc (attr := simp)]
theorem sequentialHeadInclusion_limOneπ :
    sequentialHeadInclusion A ≫ sequentialLimOneπ A = 0 := by
  rw [← sequentialHeadInclusion_difference, Category.assoc,
    sequentialDifference_comp_limOneπ, comp_zero]

/-- Dropping the first coordinate induces the native cokernel map. -/
def sequentialLimOneSuccessorHom :
    sequentialLimOne A ⟶ sequentialLimOne (sequentialSuccessorTower A) :=
  cokernel.map (sequentialDifference A)
    (sequentialDifference (sequentialSuccessorTower A))
    (sequentialSuccessorDrop A) (sequentialSuccessorDrop A)
    (sequentialSuccessorDrop_difference A)

@[reassoc (attr := simp)]
theorem sequentialLimOneSuccessorHom_π :
    sequentialLimOneπ A ≫ sequentialLimOneSuccessorHom A =
      sequentialSuccessorDrop A ≫ sequentialLimOneπ (sequentialSuccessorTower A) := by
  dsimp only [sequentialLimOneSuccessorHom, sequentialLimOneπ, cokernel.map]
  exact cokernel.π_desc _ _ _

/-- Prepending zero descends because the first-coordinate correction is killed. -/
def sequentialLimOneSuccessorInv :
    sequentialLimOne (sequentialSuccessorTower A) ⟶ sequentialLimOne A :=
  cokernel.desc (sequentialDifference (sequentialSuccessorTower A))
    (sequentialSuccessorSection A ≫ sequentialLimOneπ A) (by
      have h := congrArg (fun f : sequentialProduct (sequentialSuccessorTower A) ⟶
          sequentialProduct A => f ≫ sequentialLimOneπ A)
        (sequentialSuccessorSection_difference A)
      simpa only [Preadditive.add_comp, Category.assoc,
        sequentialDifference_comp_limOneπ, sequentialHeadInclusion_limOneπ,
        comp_zero, zero_add] using h.symm)

@[reassoc (attr := simp)]
theorem sequentialLimOneSuccessorInv_π :
    sequentialLimOneπ (sequentialSuccessorTower A) ≫ sequentialLimOneSuccessorInv A =
      sequentialSuccessorSection A ≫ sequentialLimOneπ A := by
  dsimp only [sequentialLimOneSuccessorInv, sequentialLimOneπ]
  exact cokernel.π_desc _ _ _

/-- The omitted first coordinate does not change the original quotient class. -/
theorem sequentialSuccessorDrop_section_limOneπ :
    sequentialSuccessorDrop A ≫ sequentialSuccessorSection A ≫ sequentialLimOneπ A =
      sequentialLimOneπ A := by
  have h := congrArg (fun f : sequentialProduct A ⟶ sequentialProduct A =>
    f ≫ sequentialLimOneπ A) (sequentialSuccessorSplit_identity A)
  simpa only [Preadditive.add_comp, Category.assoc, sequentialHeadInclusion_limOneπ,
    comp_zero, add_zero, Category.id_comp] using h

/-- Removing the first tower object preserves the existing Roos cokernel. -/
def sequentialLimOneSuccessorIso :
    sequentialLimOne A ≅ sequentialLimOne (sequentialSuccessorTower A) where
  hom := sequentialLimOneSuccessorHom A
  inv := sequentialLimOneSuccessorInv A
  hom_inv_id := by
    apply (cancel_epi (sequentialLimOneπ A)).1
    simp only [Category.assoc, sequentialLimOneSuccessorHom_π_assoc,
      sequentialLimOneSuccessorHom_π, sequentialLimOneSuccessorInv_π,
      sequentialSuccessorDrop_section_limOneπ, Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (sequentialLimOneπ (sequentialSuccessorTower A))).1
    simp only [Category.assoc, sequentialLimOneSuccessorInv_π_assoc,
      sequentialLimOneSuccessorInv_π, sequentialLimOneSuccessorHom_π,
      sequentialSuccessorSection_drop_assoc, Category.id_comp, Category.comp_id]

@[reassoc (attr := simp)]
theorem sequentialLimOneSuccessorIso_hom_π :
    sequentialLimOneπ A ≫ (sequentialLimOneSuccessorIso A).hom =
      sequentialSuccessorDrop A ≫ sequentialLimOneπ (sequentialSuccessorTower A) :=
  sequentialLimOneSuccessorHom_π A

@[reassoc (attr := simp)]
theorem sequentialLimOneSuccessorIso_inv_π :
    sequentialLimOneπ (sequentialSuccessorTower A) ≫ (sequentialLimOneSuccessorIso A).inv =
      sequentialSuccessorSection A ≫ sequentialLimOneπ A :=
  sequentialLimOneSuccessorInv_π A

variable {A} {B D : ℕᵒᵖ ⥤ C}

/-- The canonical successor comparison commutes with the original coefficient maps. -/
theorem sequentialLimOneSuccessorIso_hom_naturality (α : A ⟶ B) :
    sequentialLimOneMap α ≫ (sequentialLimOneSuccessorIso B).hom =
      (sequentialLimOneSuccessorIso A).hom ≫
        sequentialLimOneMap (sequentialSuccessorMap α) := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  simp only [Category.assoc, sequentialLimOneπ_comp_map_assoc,
    sequentialLimOneπ_comp_map, sequentialLimOneSuccessorIso_hom_π_assoc,
    sequentialLimOneSuccessorIso_hom_π]
  simpa only [Category.assoc] using
    congrArg (fun f : sequentialProduct A ⟶ sequentialProduct (sequentialSuccessorTower B) =>
      f ≫ sequentialLimOneπ (sequentialSuccessorTower B))
      (sequentialSuccessorDrop_naturality A α)

/-- The inverse comparison has the same original coefficient square. -/
theorem sequentialLimOneSuccessorIso_inv_naturality (α : A ⟶ B) :
    sequentialLimOneMap (sequentialSuccessorMap α) ≫ (sequentialLimOneSuccessorIso B).inv =
      (sequentialLimOneSuccessorIso A).inv ≫ sequentialLimOneMap α := by
  apply (cancel_epi (sequentialLimOneSuccessorIso A).hom).1
  calc
    (sequentialLimOneSuccessorIso A).hom ≫
        (sequentialLimOneMap (sequentialSuccessorMap α) ≫
          (sequentialLimOneSuccessorIso B).inv) =
      ((sequentialLimOneSuccessorIso A).hom ≫
        sequentialLimOneMap (sequentialSuccessorMap α)) ≫
          (sequentialLimOneSuccessorIso B).inv := (Category.assoc _ _ _).symm
    _ = (sequentialLimOneMap α ≫ (sequentialLimOneSuccessorIso B).hom) ≫
        (sequentialLimOneSuccessorIso B).inv := by
      rw [← sequentialLimOneSuccessorIso_hom_naturality]
    _ = sequentialLimOneMap α := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = (sequentialLimOneSuccessorIso A).hom ≫
        ((sequentialLimOneSuccessorIso A).inv ≫ sequentialLimOneMap α) := by
      simp only [Iso.hom_inv_id_assoc]

def sequentialLimOneSuccessorNatIso :
    sequentialLimOneFunctor (C := C) ≅ sequentialSuccessorFunctor ⋙ sequentialLimOneFunctor :=
  NatIso.ofComponents sequentialLimOneSuccessorIso
    (fun α => sequentialLimOneSuccessorIso_hom_naturality α)

/-- Conjugation by the earned comparison is the native map of successor towers. -/
theorem sequentialLimOneSuccessor_conjugation (α : A ⟶ B) :
    (sequentialLimOneSuccessorIso A).inv ≫ sequentialLimOneMap α ≫
      (sequentialLimOneSuccessorIso B).hom =
        sequentialLimOneMap (sequentialSuccessorMap α) := by
  rw [sequentialLimOneSuccessorIso_hom_naturality, Iso.inv_hom_id_assoc]

@[simp]
theorem sequentialLimOneSuccessorMap_id (A : ℕᵒᵖ ⥤ C) :
    sequentialLimOneMap (sequentialSuccessorMap (𝟙 A)) =
      𝟙 (sequentialLimOne (sequentialSuccessorTower A)) := by
  rw [sequentialSuccessorMap_id, sequentialLimOneMap_id]

@[reassoc]
theorem sequentialLimOneSuccessorMap_comp (α : A ⟶ B) (β : B ⟶ D) :
    sequentialLimOneMap (sequentialSuccessorMap (α ≫ β)) =
      sequentialLimOneMap (sequentialSuccessorMap α) ≫
        sequentialLimOneMap (sequentialSuccessorMap β) := by
  rw [sequentialSuccessorMap_comp, sequentialLimOneMap_comp]

end CategoryTheory.Limits
