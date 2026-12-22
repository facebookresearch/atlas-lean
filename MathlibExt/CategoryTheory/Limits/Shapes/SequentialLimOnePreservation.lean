/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Whiskering

/-!
# Additive functors and sequential lim¹

The canonical product comparison intertwines the identity-minus-shift
differences of an inverse tower and its image under an additive functor.
If the functor preserves countable products and finite colimits, the
preserved cokernel comparison therefore identifies the image of lim¹
with lim¹ of the image tower.

The comparison retains the original quotient projection. It is natural
both in tower maps and in natural transformations of coefficient functors.
The object and morphism universes of both categories are independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Limits

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasCountableProducts C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasCountableProducts D]

/-- The canonical product comparison respects a map of inverse towers. -/
@[reassoc]
theorem piComparison_sequentialProductMap (H : C ⥤ D)
    {T S : ℕᵒᵖ ⥤ C} (η : T ⟶ S) :
    H.map (sequentialProductMap η) ≫ piComparison H (fun n : ℕ => S.obj (op n)) =
      piComparison H (fun n : ℕ => T.obj (op n)) ≫
        sequentialProductMap (whiskerRight η H) := by
  apply Pi.hom_ext
  intro n
  calc
    (H.map (sequentialProductMap η) ≫
        piComparison H (fun n : ℕ => S.obj (op n))) ≫
        Pi.π (fun n : ℕ => (S ⋙ H).obj (op n)) n =
      H.map (sequentialProductMap η ≫ Pi.π (fun n : ℕ => S.obj (op n)) n) := by
        rw [Category.assoc, piComparison_comp_π, ← H.map_comp]
    _ = H.map (Pi.π (fun n : ℕ => T.obj (op n)) n ≫ η.app (op n)) := by
        rw [sequentialProductMap_π]
    _ = H.map (Pi.π (fun n : ℕ => T.obj (op n)) n) ≫ H.map (η.app (op n)) :=
        H.map_comp _ _
    _ = (piComparison H (fun n : ℕ => T.obj (op n)) ≫
        sequentialProductMap (whiskerRight η H)) ≫
        Pi.π (fun n : ℕ => (S ⋙ H).obj (op n)) n := by
        simp only [Category.assoc, sequentialProductMap_π,
          piComparison_comp_π_assoc]

/-- A natural transformation of coefficient functors respects the same product projections. -/
@[reassoc]
theorem piComparison_sequentialProduct_coefficient (H K : C ⥤ D)
    (α : H ⟶ K) (T : ℕᵒᵖ ⥤ C) :
    α.app (sequentialProduct T) ≫ piComparison K (fun n : ℕ => T.obj (op n)) =
      piComparison H (fun n : ℕ => T.obj (op n)) ≫
        sequentialProductMap (whiskerLeft T α) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, piComparison_comp_π, sequentialProductMap_π,
    piComparison_comp_π_assoc]
  exact (α.naturality (Pi.π (fun n : ℕ => T.obj (op n)) n)).symm

/-- Additivity preserves the signed Roos difference through the canonical product comparison. -/
@[reassoc]
theorem map_sequentialDifference_piComparison (H : C ⥤ D) [H.Additive]
    (T : ℕᵒᵖ ⥤ C) :
    H.map (sequentialDifference T) ≫ piComparison H (fun n : ℕ => T.obj (op n)) =
      piComparison H (fun n : ℕ => T.obj (op n)) ≫ sequentialDifference (T ⋙ H) := by
  apply Pi.hom_ext
  intro n
  calc
    (H.map (sequentialDifference T) ≫
        piComparison H (fun n : ℕ => T.obj (op n))) ≫
        Pi.π (fun n : ℕ => (T ⋙ H).obj (op n)) n =
      H.map (sequentialDifference T ≫ Pi.π (fun n : ℕ => T.obj (op n)) n) := by
        rw [Category.assoc, piComparison_comp_π, ← H.map_comp]
    _ = H.map (Pi.π (fun n : ℕ => T.obj (op n)) n) -
        H.map (Pi.π (fun n : ℕ => T.obj (op n)) (n + 1)) ≫
          H.map (T.map (homOfLE (Nat.le_succ n)).op) := by
        rw [sequentialDifference_π, H.map_sub, H.map_comp]
    _ = (piComparison H (fun n : ℕ => T.obj (op n)) ≫
        sequentialDifference (T ⋙ H)) ≫
        Pi.π (fun n : ℕ => (T ⋙ H).obj (op n)) n := by
        simp only [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
          piComparison_comp_π, piComparison_comp_π_assoc]

section Cokernels

variable [HasCokernels C] [HasCokernels D]
  (H : C ⥤ D) [H.Additive] [PreservesLimitsOfShape (Discrete ℕ) H]
  [PreservesFiniteColimits H]

/-- Preserve the cokernel of the original difference, then transport it along
the canonical isomorphism of the countable products. -/
def sequentialLimOnePreservedIso (T : ℕᵒᵖ ⥤ C) :
    H.obj (sequentialLimOne T) ≅ sequentialLimOne (T ⋙ H) :=
  PreservesCokernel.iso H (sequentialDifference T) ≪≫
    cokernel.mapIso (H.map (sequentialDifference T)) (sequentialDifference (T ⋙ H))
      (asIso (piComparison H (fun n : ℕ => T.obj (op n))))
      (asIso (piComparison H (fun n : ℕ => T.obj (op n))))
      (map_sequentialDifference_piComparison H T)

/-- The comparison carries the image of the original lim¹ projection to
the projection of the image tower through the canonical product map. -/
@[reassoc]
theorem sequentialLimOnePreservedIso_π (T : ℕᵒᵖ ⥤ C) :
    H.map (sequentialLimOneπ T) ≫ (sequentialLimOnePreservedIso H T).hom =
      piComparison H (fun n : ℕ => T.obj (op n)) ≫ sequentialLimOneπ (T ⋙ H) := by
  change H.map (cokernel.π (sequentialDifference T)) ≫
      ((PreservesCokernel.iso H (sequentialDifference T)).hom ≫
        cokernel.map (H.map (sequentialDifference T)) (sequentialDifference (T ⋙ H))
          (piComparison H (fun n : ℕ => T.obj (op n)))
          (piComparison H (fun n : ℕ => T.obj (op n))) _) = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _

/-- The inverse comparison retains the same image of the original quotient projection. -/
@[reassoc]
theorem sequentialLimOnePreservedIso_π_inv (T : ℕᵒᵖ ⥤ C) :
    piComparison H (fun n : ℕ => T.obj (op n)) ≫ sequentialLimOneπ (T ⋙ H) ≫
        (sequentialLimOnePreservedIso H T).inv = H.map (sequentialLimOneπ T) := by
  rw [← Category.assoc, ← sequentialLimOnePreservedIso_π H T,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem map_sequentialLimOneπ_epi (T : ℕᵒᵖ ⥤ C) :
    Epi (H.map (sequentialLimOneπ T)) := by
  have h : H.map (sequentialLimOneπ T) =
      cokernel.π (H.map (sequentialDifference T)) ≫
        (PreservesCokernel.iso H (sequentialDifference T)).inv := by
    apply (cancel_mono (PreservesCokernel.iso H (sequentialDifference T)).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact PreservesCokernel.π_iso_hom H (sequentialDifference T)
  rw [h]
  infer_instance

/-- Naturality uses the original tower map on both lim¹ cokernels. -/
@[reassoc]
theorem sequentialLimOnePreservedIso_naturality {T S : ℕᵒᵖ ⥤ C} (η : T ⟶ S) :
    H.map (sequentialLimOneMap η) ≫ (sequentialLimOnePreservedIso H S).hom =
      (sequentialLimOnePreservedIso H T).hom ≫ sequentialLimOneMap (whiskerRight η H) := by
  letI := map_sequentialLimOneπ_epi H T
  apply (cancel_epi (H.map (sequentialLimOneπ T))).1
  calc
    H.map (sequentialLimOneπ T) ≫
        (H.map (sequentialLimOneMap η) ≫ (sequentialLimOnePreservedIso H S).hom) =
      H.map (sequentialProductMap η) ≫
        (H.map (sequentialLimOneπ S) ≫ (sequentialLimOnePreservedIso H S).hom) := by
        rw [← Category.assoc, ← H.map_comp, sequentialLimOneπ_comp_map,
          H.map_comp, Category.assoc]
    _ = (piComparison H (fun n : ℕ => T.obj (op n)) ≫
        sequentialProductMap (whiskerRight η H)) ≫ sequentialLimOneπ (S ⋙ H) := by
        rw [sequentialLimOnePreservedIso_π, ← Category.assoc,
          piComparison_sequentialProductMap]
    _ = H.map (sequentialLimOneπ T) ≫
        ((sequentialLimOnePreservedIso H T).hom ≫
          sequentialLimOneMap (whiskerRight η H)) := by
        rw [Category.assoc, ← sequentialLimOneπ_comp_map, ← Category.assoc,
          ← sequentialLimOnePreservedIso_π H T, Category.assoc]

/-- The object comparisons form a natural isomorphism of the existing lim¹ functors. -/
def sequentialLimOnePreservedNatIso :
    sequentialLimOneFunctor ⋙ H ≅
      (whiskeringRight ℕᵒᵖ C D).obj H ⋙ sequentialLimOneFunctor :=
  NatIso.ofComponents (sequentialLimOnePreservedIso H)
    (fun η => sequentialLimOnePreservedIso_naturality H η)

variable (K : C ⥤ D) [K.Additive] [PreservesLimitsOfShape (Discrete ℕ) K]
  [PreservesFiniteColimits K]

/-- Naturality in the coefficient functor uses the actual induced map of image towers. -/
@[reassoc]
theorem sequentialLimOnePreservedIso_coefficient (α : H ⟶ K) (T : ℕᵒᵖ ⥤ C) :
    α.app (sequentialLimOne T) ≫ (sequentialLimOnePreservedIso K T).hom =
      (sequentialLimOnePreservedIso H T).hom ≫ sequentialLimOneMap (whiskerLeft T α) := by
  letI := map_sequentialLimOneπ_epi H T
  apply (cancel_epi (H.map (sequentialLimOneπ T))).1
  calc
    H.map (sequentialLimOneπ T) ≫
        (α.app (sequentialLimOne T) ≫ (sequentialLimOnePreservedIso K T).hom) =
      α.app (sequentialProduct T) ≫
        (K.map (sequentialLimOneπ T) ≫ (sequentialLimOnePreservedIso K T).hom) := by
        rw [← Category.assoc, α.naturality, Category.assoc]
    _ = (piComparison H (fun n : ℕ => T.obj (op n)) ≫
        sequentialProductMap (whiskerLeft T α)) ≫ sequentialLimOneπ (T ⋙ K) := by
        rw [sequentialLimOnePreservedIso_π, ← Category.assoc,
          piComparison_sequentialProduct_coefficient]
    _ = H.map (sequentialLimOneπ T) ≫
        ((sequentialLimOnePreservedIso H T).hom ≫
          sequentialLimOneMap (whiskerLeft T α)) := by
        rw [Category.assoc, ← sequentialLimOneπ_comp_map, ← Category.assoc,
          ← sequentialLimOnePreservedIso_π H T, Category.assoc]

end Cokernels

end CategoryTheory.Limits
