/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Whiskering

/-!
# Original sequential products after removing the first object

The product of an inverse tower is the product of its first object and the
successor product. The original projections give this decomposition. Dropping
the first coordinate commutes with the native identity-minus-shift difference.
Prepending zero has one first-coordinate correction, recorded explicitly.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

/-- Reindex an inverse sequence by the original successor indices. -/
def sequentialSuccessorIndex : ℕᵒᵖ ⥤ ℕᵒᵖ where
  obj i := op (i.unop + 1)
  map {i j} f := (homOfLE (Nat.succ_le_succ (leOfHom f.unop))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

variable {C : Type u} [Category.{v} C]

abbrev sequentialSuccessorTower (A : ℕᵒᵖ ⥤ C) : ℕᵒᵖ ⥤ C :=
  sequentialSuccessorIndex ⋙ A

abbrev sequentialSuccessorMap {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    sequentialSuccessorTower A ⟶ sequentialSuccessorTower B :=
  Functor.whiskerLeft sequentialSuccessorIndex α

@[simp]
theorem sequentialSuccessorTower_step (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialSuccessorTower A).map ((homOfLE (Nat.le_succ n)).op) =
      A.map ((homOfLE (Nat.le_succ (n + 1))).op) := rfl

@[simp]
theorem sequentialSuccessorMap_app {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) (n : ℕ) :
    (sequentialSuccessorMap α).app (op n) = α.app (op (n + 1)) := rfl

@[simp]
theorem sequentialSuccessorMap_id (A : ℕᵒᵖ ⥤ C) :
    sequentialSuccessorMap (𝟙 A) = 𝟙 (sequentialSuccessorTower A) := by
  ext i
  rfl

@[reassoc]
theorem sequentialSuccessorMap_comp {A B D : ℕᵒᵖ ⥤ C} (α : A ⟶ B) (β : B ⟶ D) :
    sequentialSuccessorMap (α ≫ β) = sequentialSuccessorMap α ≫ sequentialSuccessorMap β := by
  ext i
  rfl

def sequentialSuccessorFunctor : (ℕᵒᵖ ⥤ C) ⥤ (ℕᵒᵖ ⥤ C) where
  obj := sequentialSuccessorTower
  map := sequentialSuccessorMap
  map_id := sequentialSuccessorMap_id
  map_comp := sequentialSuccessorMap_comp

section Products

variable [HasCountableProducts C] (A : ℕᵒᵖ ⥤ C)

abbrev sequentialHeadProjection : sequentialProduct A ⟶ A.obj (op 0) :=
  Pi.π (fun n : ℕ => A.obj (op n)) 0

/-- Drop the first coordinate using the original successor projections. -/
def sequentialSuccessorDrop : sequentialProduct A ⟶
    sequentialProduct (sequentialSuccessorTower A) :=
  Pi.lift (fun n : ℕ => Pi.π (fun k : ℕ => A.obj (op k)) (n + 1))

@[reassoc (attr := simp)]
theorem sequentialSuccessorDrop_π (n : ℕ) :
    sequentialSuccessorDrop A ≫
      Pi.π (fun k : ℕ => (sequentialSuccessorTower A).obj (op k)) n =
        Pi.π (fun k : ℕ => A.obj (op k)) (n + 1) := by
  change Pi.lift (fun k : ℕ => Pi.π (fun j : ℕ => A.obj (op j)) (k + 1)) ≫
      Pi.π (fun k : ℕ => A.obj (op (k + 1))) n =
    Pi.π (fun j : ℕ => A.obj (op j)) (n + 1)
  exact Pi.lift_comp_π _ n

/-- Merge an original first coordinate and an arbitrary successor-product map. -/
def sequentialSuccessorMerge {W : C} (a : W ⟶ A.obj (op 0))
    (b : W ⟶ sequentialProduct (sequentialSuccessorTower A)) : W ⟶ sequentialProduct A :=
  Pi.lift (fun n : ℕ => match n with
    | 0 => a
    | k + 1 => b ≫ Pi.π (fun j : ℕ => (sequentialSuccessorTower A).obj (op j)) k)

@[reassoc (attr := simp)]
theorem sequentialSuccessorMerge_head {W : C} (a : W ⟶ A.obj (op 0))
    (b : W ⟶ sequentialProduct (sequentialSuccessorTower A)) :
    sequentialSuccessorMerge A a b ≫ sequentialHeadProjection A = a := by
  simp only [sequentialSuccessorMerge, sequentialHeadProjection, Pi.lift_comp_π] <;> rfl

@[reassoc (attr := simp)]
theorem sequentialSuccessorMerge_π {W : C} (a : W ⟶ A.obj (op 0))
    (b : W ⟶ sequentialProduct (sequentialSuccessorTower A)) (n : ℕ) :
    sequentialSuccessorMerge A a b ≫ Pi.π (fun k : ℕ => A.obj (op k)) (n + 1) =
      b ≫ Pi.π (fun k : ℕ => (sequentialSuccessorTower A).obj (op k)) n := by
  simp only [sequentialSuccessorMerge, Pi.lift_comp_π] <;> rfl

@[reassoc (attr := simp)]
theorem sequentialSuccessorMerge_drop {W : C} (a : W ⟶ A.obj (op 0))
    (b : W ⟶ sequentialProduct (sequentialSuccessorTower A)) :
    sequentialSuccessorMerge A a b ≫ sequentialSuccessorDrop A = b := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialSuccessorDrop_π]
  exact sequentialSuccessorMerge_π A a b n

theorem sequentialSuccessorMerge_unique {W : C} (a : W ⟶ A.obj (op 0))
    (b : W ⟶ sequentialProduct (sequentialSuccessorTower A))
    (m : W ⟶ sequentialProduct A) (hhead : m ≫ sequentialHeadProjection A = a)
    (hdrop : m ≫ sequentialSuccessorDrop A = b) :
    m = sequentialSuccessorMerge A a b := by
  apply Pi.hom_ext
  intro n
  cases n with
  | zero => simpa only [sequentialHeadProjection, sequentialSuccessorMerge_head] using hhead
  | succ n =>
      calc
        m ≫ Pi.π (fun k : ℕ => A.obj (op k)) (n + 1) =
            (m ≫ sequentialSuccessorDrop A) ≫
              Pi.π (fun k : ℕ => (sequentialSuccessorTower A).obj (op k)) n := by
          rw [Category.assoc, sequentialSuccessorDrop_π]
          rfl
        _ = b ≫ Pi.π (fun k : ℕ => (sequentialSuccessorTower A).obj (op k)) n := by rw [hdrop]
        _ = sequentialSuccessorMerge A a b ≫ Pi.π (fun k : ℕ => A.obj (op k)) (n + 1) :=
          (sequentialSuccessorMerge_π A a b n).symm

/-- The original product is limiting over its first object and successor product. -/
def sequentialSuccessorSplitFan :
    BinaryFan (A.obj (op 0)) (sequentialProduct (sequentialSuccessorTower A)) :=
  BinaryFan.mk (sequentialHeadProjection A) (sequentialSuccessorDrop A)

def sequentialSuccessorSplitFanIsLimit : IsLimit (sequentialSuccessorSplitFan A) :=
  BinaryFan.IsLimit.mk _ (sequentialSuccessorMerge A)
    (sequentialSuccessorMerge_head A) (sequentialSuccessorMerge_drop A)
    (sequentialSuccessorMerge_unique A)

/-- The canonical chart for any chosen binary product of those two objects. -/
def sequentialSuccessorProductIso
    [HasBinaryProduct (A.obj (op 0)) (sequentialProduct (sequentialSuccessorTower A))] :
    sequentialProduct A ≅
      A.obj (op 0) ⨯ sequentialProduct (sequentialSuccessorTower A) where
  hom := prod.lift (sequentialHeadProjection A) (sequentialSuccessorDrop A)
  inv := sequentialSuccessorMerge A prod.fst prod.snd
  hom_inv_id := by
    apply Pi.hom_ext
    intro n
    cases n with
    | zero =>
        simpa only [sequentialHeadProjection, Category.assoc,
          sequentialSuccessorMerge_head, prod.lift_fst, Category.id_comp] <;> rfl
    | succ n =>
        simp only [Category.assoc, sequentialSuccessorMerge_π, Category.id_comp]
        exact (prod.lift_snd_assoc (sequentialHeadProjection A) (sequentialSuccessorDrop A)
          (Pi.π (fun k : ℕ => (sequentialSuccessorTower A).obj (op k)) n)).trans
            (sequentialSuccessorDrop_π A n)
  inv_hom_id := by
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, sequentialSuccessorMerge_head,
        Category.id_comp] <;> rfl
    · simp only [Category.assoc, prod.lift_snd, sequentialSuccessorMerge_drop,
        Category.id_comp] <;> rfl

end Products

section Difference

variable [Preadditive C] [HasCountableProducts C] (A : ℕᵒᵖ ⥤ C)

/-- The original first-coordinate inclusion into the sequential product. -/
abbrev sequentialHeadInclusion : A.obj (op 0) ⟶ sequentialProduct A :=
  sequentialSuccessorMerge A (𝟙 _) 0

/-- Prepend zero to the original successor product. -/
abbrev sequentialSuccessorSection : sequentialProduct (sequentialSuccessorTower A) ⟶
    sequentialProduct A :=
  sequentialSuccessorMerge A 0 (𝟙 _)

@[reassoc (attr := simp)]
theorem sequentialHeadInclusion_head :
    sequentialHeadInclusion A ≫ sequentialHeadProjection A = 𝟙 _ :=
  sequentialSuccessorMerge_head _ _ _

@[reassoc (attr := simp)]
theorem sequentialHeadInclusion_π (n : ℕ) :
    sequentialHeadInclusion A ≫ Pi.π (fun k : ℕ => A.obj (op k)) (n + 1) = 0 := by
  simp only [sequentialHeadInclusion, sequentialSuccessorMerge_π, zero_comp]
  rfl

@[reassoc (attr := simp)]
theorem sequentialSuccessorSection_head :
    sequentialSuccessorSection A ≫ sequentialHeadProjection A = 0 :=
  sequentialSuccessorMerge_head _ _ _

@[reassoc (attr := simp)]
theorem sequentialSuccessorSection_π (n : ℕ) :
    sequentialSuccessorSection A ≫ Pi.π (fun k : ℕ => A.obj (op k)) (n + 1) =
      Pi.π (fun k : ℕ => (sequentialSuccessorTower A).obj (op k)) n := by
  simp only [sequentialSuccessorSection, sequentialSuccessorMerge_π, Category.id_comp]
  rfl

@[reassoc (attr := simp)]
theorem sequentialSuccessorSection_drop :
    sequentialSuccessorSection A ≫ sequentialSuccessorDrop A = 𝟙 _ :=
  sequentialSuccessorMerge_drop _ _ _

/-- The first-coordinate and successor coordinates reconstruct the original product. -/
theorem sequentialSuccessorSplit_identity :
    sequentialSuccessorDrop A ≫ sequentialSuccessorSection A +
      sequentialHeadProjection A ≫ sequentialHeadInclusion A = 𝟙 _ := by
  apply Pi.hom_ext
  intro n
  cases n with
  | zero =>
      simpa only [Preadditive.add_comp, Category.assoc, sequentialHeadProjection,
        sequentialSuccessorSection_head, sequentialHeadInclusion_head,
        comp_zero, Category.comp_id, Category.id_comp, zero_add] <;> rfl
  | succ n =>
      simp only [Preadditive.add_comp, Category.assoc, sequentialSuccessorSection_π,
        sequentialHeadInclusion_π, comp_zero, add_zero, Category.id_comp]
      exact sequentialSuccessorDrop_π A n

/-- Dropping the first coordinate commutes with the original Roos difference. -/
theorem sequentialSuccessorDrop_difference :
    sequentialDifference A ≫ sequentialSuccessorDrop A =
      sequentialSuccessorDrop A ≫ sequentialDifference (sequentialSuccessorTower A) := by
  apply Pi.hom_ext
  intro n
  have hA := sequentialDifference_π A (n + 1)
  have hS := sequentialDifference_π (sequentialSuccessorTower A) n
  rw [sequentialSuccessorTower_step] at hS
  have hdrop := sequentialSuccessorDrop_π A n
  have hstep := sequentialSuccessorDrop_π_assoc A (n + 1)
    (A.map ((homOfLE (Nat.le_succ (n + 1))).op))
  simp only [Category.assoc, hdrop, hA, hS, Preadditive.comp_sub, hstep]

/-- The Roos difference is the identity on the actual first-coordinate inclusion. -/
theorem sequentialHeadInclusion_difference :
    sequentialHeadInclusion A ≫ sequentialDifference A = sequentialHeadInclusion A := by
  apply Pi.hom_ext
  intro n
  cases n with
  | zero =>
      simpa only [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
        sequentialHeadProjection, sequentialHeadInclusion_head,
        sequentialHeadInclusion_π, sequentialHeadInclusion_π_assoc,
        zero_comp, sub_zero] <;> rfl
  | succ n =>
      simp only [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
        sequentialHeadInclusion_π, sequentialHeadInclusion_π_assoc,
        zero_comp, sub_self] <;> rfl

abbrev sequentialSuccessorBoundary :
    sequentialProduct (sequentialSuccessorTower A) ⟶ A.obj (op 0) :=
  Pi.π (fun k : ℕ => (sequentialSuccessorTower A).obj (op k)) 0 ≫
    A.map ((homOfLE (Nat.le_succ 0)).op)

/-- Prepending zero has exactly the original first-coordinate correction. -/
theorem sequentialSuccessorSection_difference :
    sequentialSuccessorSection A ≫ sequentialDifference A +
      sequentialSuccessorBoundary A ≫ sequentialHeadInclusion A =
        sequentialDifference (sequentialSuccessorTower A) ≫ sequentialSuccessorSection A := by
  apply Pi.hom_ext
  intro n
  cases n with
  | zero =>
      have hA := sequentialDifference_π A 0
      have hzero : sequentialSuccessorSection A ≫
          Pi.π (fun k : ℕ => A.obj (op k)) 0 = 0 :=
        sequentialSuccessorSection_head A
      have hhead : sequentialHeadInclusion A ≫
          Pi.π (fun k : ℕ => A.obj (op k)) 0 = 𝟙 _ :=
        sequentialHeadInclusion_head A
      have hstep : sequentialSuccessorSection A ≫
          Pi.π (fun k : ℕ => A.obj (op k)) 1 ≫
            A.map ((homOfLE (Nat.le_succ 0)).op) = sequentialSuccessorBoundary A :=
        sequentialSuccessorSection_π_assoc A 0 (A.map ((homOfLE (Nat.le_succ 0)).op))
      simp only [Preadditive.add_comp, Category.assoc, hA, Preadditive.comp_sub,
        hzero, hhead, hstep, Category.comp_id, comp_zero, zero_sub, neg_add_cancel]
  | succ n =>
      have hA := sequentialDifference_π A (n + 1)
      have hS := sequentialDifference_π (sequentialSuccessorTower A) n
      rw [sequentialSuccessorTower_step] at hS
      have hsection := sequentialSuccessorSection_π A n
      have hhead := sequentialHeadInclusion_π A n
      have hstep := sequentialSuccessorSection_π_assoc A (n + 1)
        (A.map ((homOfLE (Nat.le_succ (n + 1))).op))
      simp only [Preadditive.add_comp, Category.assoc, hA, Preadditive.comp_sub,
        hsection, hhead, hstep, comp_zero, add_zero, hS]

/-- The original coefficient maps commute with dropping the first coordinate. -/
theorem sequentialSuccessorDrop_naturality {B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    sequentialProductMap α ≫ sequentialSuccessorDrop B =
      sequentialSuccessorDrop A ≫ sequentialProductMap (sequentialSuccessorMap α) := by
  apply Pi.hom_ext
  intro n
  have hB := sequentialSuccessorDrop_π B n
  have hmap := sequentialProductMap_π α (n + 1)
  have hmapS := sequentialProductMap_π (sequentialSuccessorMap α) n
  have hdrop := sequentialSuccessorDrop_π_assoc A n (α.app (op (n + 1)))
  simp only [Category.assoc, hB, hmap, hmapS, sequentialSuccessorMap_app, hdrop]

end Difference

end CategoryTheory.Limits
