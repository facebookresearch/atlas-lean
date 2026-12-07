/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

The hexagon-coordinate arguments adapt the native graded-object proofs
of Joël Riou, Copyright (c) 2024, released under Apache 2.0.
-/
module

public import MathlibExt.Algebra.Homology.GradedHomology.Koszul
public import MathlibExt.Algebra.Category.ModuleCat.UniverseTensorExactness
public import Mathlib.CategoryTheory.GradedObject.Braiding

/-!
# The canonical Koszul braiding on nonnegative graded modules

The existing graded tensor and existing Koszul swap define a scoped
braided and symmetric structure. Its hexagons use the already proved
integer sign laws and the native threefold tensor coordinates. All
tensor objects, unitors and associators remain canonical.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace CategoryTheory.GradedObject.Koszul

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Gr" => GradedObject ℕ MC

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

private theorem tensor_zsmul_left {A B C D : MC} (f : A ⟶ B) (g : C ⟶ D) (n : ℤ) :
    (n • f) ⊗ₘ g = n • (f ⊗ₘ g) := by
  have h : (n • f) ▷ C = n • (f ▷ C) := (tensorRight C).map_zsmul f n
  rw [tensorHom_def, h, Preadditive.zsmul_comp, tensorHom_def]

private theorem tensor_zsmul_right {A B C D : MC} (f : A ⟶ B) (g : C ⟶ D) (n : ℤ) :
    f ⊗ₘ (n • g) = n • (f ⊗ₘ g) := by
  have h : B ◁ (n • g) = n • (B ◁ g) := (tensorLeft B).map_zsmul g n
  rw [tensorHom_def, h, Preadditive.comp_zsmul, Preadditive.zsmul_comp, tensorHom_def]

/-- The existing Koszul swap satisfies the forward native hexagon. -/
theorem hexagon_forward (X Y Z : Gr) :
    (α_ X Y Z).hom ≫ (HomologicalComplex.GradedHomology.koszulSwap X (Y ⊗ Z)).hom ≫
        (α_ Y Z X).hom =
      (HomologicalComplex.GradedHomology.koszulSwap X Y).hom ▷ Z ≫
        (α_ Y X Z).hom ≫ Y ◁ (HomologicalComplex.GradedHomology.koszulSwap X Z).hom := by
  ext k p q r h
  dsimp [HomologicalComplex.GradedHomology.koszulSwap,
    HomologicalComplex.GradedHomology.koszulSwapHom]
  conv_lhs =>
    rw [GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc,
      GradedObject.Monoidal.ιTensorObj₃_eq X Y Z p q r k h _ rfl,
      Category.assoc, GradedObject.Monoidal.ι_tensorObjDesc_assoc]
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    rw [Category.assoc, ← MonoidalCategory.id_tensorHom,
      BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_tensor_right_hom,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      MonoidalCategory.tensorHom_id,
      ← GradedObject.Monoidal.ιTensorObj₃'_eq_assoc Y Z X q r p k
        (by rw [Nat.add_comm _ p, ← Nat.add_assoc, h]) _ rfl,
      GradedObject.Monoidal.ιTensorObj₃'_associator_hom, Iso.inv_hom_id_assoc]
  conv_rhs =>
    rw [GradedObject.Monoidal.ιTensorObj₃'_eq X Y Z p q r k h _ rfl,
      Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
      ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.id_comp, GradedObject.Monoidal.ι_tensorObjDesc]
    simp only [tensor_zsmul_left, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    rw [GradedObject.categoryOfGradedObjects_id, MonoidalCategory.comp_tensor_id,
      Category.assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
      ← GradedObject.Monoidal.ιTensorObj₃'_eq_assoc Y X Z q p r k
        (by rw [Nat.add_comm q p, h]) (p + q) (Nat.add_comm q p),
      GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc,
      GradedObject.Monoidal.ιTensorObj₃_eq Y X Z q p r k
        (by rw [Nat.add_comm q p, h]) _ rfl, Category.assoc,
      GradedObject.Monoidal.ι_tensorHom, GradedObject.categoryOfGradedObjects_id,
      ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
      ← MonoidalCategory.id_tensor_comp_assoc, GradedObject.Monoidal.ι_tensorObjDesc]
    simp only [tensor_zsmul_right, Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul]
    rw [MonoidalCategory.id_tensor_comp, Category.assoc,
      ← MonoidalCategory.id_tensor_comp_assoc, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← GradedObject.Monoidal.ιTensorObj₃_eq Y Z X q r p k
        (by rw [Nat.add_comm _ p, ← Nat.add_assoc, h]) (p + r) (Nat.add_comm _ _)]
  rw [HomologicalComplex.GradedHomology.sign_add_right]

/-- The same existing Koszul swap satisfies the reverse native hexagon. -/
theorem hexagon_reverse (X Y Z : Gr) :
    (α_ X Y Z).inv ≫ (HomologicalComplex.GradedHomology.koszulSwap (X ⊗ Y) Z).hom ≫
        (α_ Z X Y).inv =
      X ◁ (HomologicalComplex.GradedHomology.koszulSwap Y Z).hom ≫
        (α_ X Z Y).inv ≫ (HomologicalComplex.GradedHomology.koszulSwap X Z).hom ▷ Y := by
  ext k p q r h
  dsimp [HomologicalComplex.GradedHomology.koszulSwap,
    HomologicalComplex.GradedHomology.koszulSwapHom]
  conv_lhs =>
    rw [GradedObject.Monoidal.ιTensorObj₃_associator_inv_assoc,
      GradedObject.Monoidal.ιTensorObj₃'_eq X Y Z p q r k h _ rfl,
      Category.assoc, GradedObject.Monoidal.ι_tensorObjDesc_assoc]
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    rw [Category.assoc, ← MonoidalCategory.tensorHom_id,
      BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_tensor_left_hom,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      MonoidalCategory.id_tensorHom,
      ← GradedObject.Monoidal.ιTensorObj₃_eq_assoc Z X Y r p q k
        (by rw [Nat.add_assoc, Nat.add_comm r, h]) _ rfl,
      GradedObject.Monoidal.ιTensorObj₃_associator_inv, Iso.hom_inv_id_assoc]
  conv_rhs =>
    rw [GradedObject.Monoidal.ιTensorObj₃_eq X Y Z p q r k h _ rfl,
      Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
      ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.id_comp, GradedObject.Monoidal.ι_tensorObjDesc]
    simp only [tensor_zsmul_right, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    rw [GradedObject.categoryOfGradedObjects_id, MonoidalCategory.id_tensor_comp,
      Category.assoc, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
      ← GradedObject.Monoidal.ιTensorObj₃_eq_assoc X Z Y p r q k
        (by rw [Nat.add_assoc, Nat.add_comm r, ← Nat.add_assoc, h]) (q + r) (Nat.add_comm _ _),
      GradedObject.Monoidal.ιTensorObj₃_associator_inv_assoc,
      GradedObject.Monoidal.ιTensorObj₃'_eq X Z Y p r q k
        (by rw [Nat.add_assoc, Nat.add_comm r, ← Nat.add_assoc, h]) _ rfl,
      Category.assoc, GradedObject.Monoidal.ι_tensorHom, GradedObject.categoryOfGradedObjects_id,
      ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id,
      ← MonoidalCategory.comp_tensor_id_assoc, GradedObject.Monoidal.ι_tensorObjDesc]
    simp only [tensor_zsmul_left, Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul]
    rw [MonoidalCategory.comp_tensor_id, Category.assoc,
      ← MonoidalCategory.comp_tensor_id_assoc, MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_id,
      ← GradedObject.Monoidal.ιTensorObj₃'_eq Z X Y r p q k
        (by rw [Nat.add_assoc, Nat.add_comm r, h]) (p + r) (Nat.add_comm _ _)]
  simp only [HomologicalComplex.GradedHomology.sign_add_left, mul_comm]

/-- The scoped braiding is the already defined graded Koszul swap. -/
scoped instance braidedCategory : BraidedCategory Gr where
  braiding X Y := HomologicalComplex.GradedHomology.koszulSwap X Y
  braiding_naturality_left f Z := by
    simpa only [HomologicalComplex.GradedHomology.koszulSwap, tensorHom_id, id_tensorHom] using
      HomologicalComplex.GradedHomology.koszulSwapHom_naturality f (𝟙 Z)
  braiding_naturality_right := fun X {Y Z} f => by
    simpa only [HomologicalComplex.GradedHomology.koszulSwap, tensorHom_id, id_tensorHom] using
      HomologicalComplex.GradedHomology.koszulSwapHom_naturality (𝟙 X) f
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse

attribute [local instance] braidedCategory

/-- The scoped Koszul braiding is symmetric by the existing signed involution theorem. -/
scoped instance symmetricCategory : SymmetricCategory Gr where
  symmetry X Y := HomologicalComplex.GradedHomology.koszulSwapHom_involutive X Y

end CategoryTheory.GradedObject.Koszul
