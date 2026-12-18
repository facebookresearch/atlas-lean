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

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofree
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The difference between two cofree inverse sequences

Let X be an inverse sequence in an abelian category C with finite products. Write U(X) for
the cofree envelope of its object family. Its value at n is the product of X₀, …, Xₙ. Let
X⁺ have object family 0, X₀, X₁, … and the original successor transitions after the first
zero transition. The cofree difference U(X) → U(X⁺) has coordinates
`0, y₀ − t₀ y₁, …, yₙ₋₁ − tₙ₋₁ yₙ` at n, where tᵢ : Xᵢ₊₁ → Xᵢ.

The difference commutes with truncation and with every morphism of inverse sequences. The
adjunction unit X → U(X) is killed by it. These constructions use finite products only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite
open scoped ZeroObject

namespace CategoryTheory.Limits

universe u v

variable (C : Type u) [Category.{v} C] [Abelian C] [HasFiniteProducts C]

/-- The shifted object family starts with zero and then retains the original objects. -/
abbrev sequentialCofreeShiftObj (X : ℕᵒᵖ ⥤ C) : ℕ → C
  | 0 => 0
  | n + 1 => X.obj (op n)

/-- The shifted sequence has a zero first transition and the original later transitions. -/
def sequentialCofreeShiftTransition (X : ℕᵒᵖ ⥤ C) :
    ∀ n : ℕ, sequentialCofreeShiftObj C X (n + 1) ⟶ sequentialCofreeShiftObj C X n
  | 0 => 0
  | n + 1 => X.map (homOfLE (Nat.le_succ n)).op

/-- An inverse sequence with coefficient family 0, X₀, X₁, … . -/
abbrev sequentialCofreeShift (X : ℕᵒᵖ ⥤ C) : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (sequentialCofreeShiftTransition C X)

/-- A sequence morphism acts by zero in the new first object and by its original components. -/
def sequentialCofreeShiftMap {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    sequentialCofreeShift C X ⟶ sequentialCofreeShift C Y :=
  NatTrans.ofOpSequence
    (fun n => match n with
      | 0 => 0
      | n + 1 => α.app (op n))
    (fun n => by
      cases n with
      | zero =>
          simp only [Functor.ofOpSequence_map_homOfLE_succ,
            sequentialCofreeShiftTransition, comp_zero, zero_comp]
      | succ n =>
          change X.map (homOfLE (Nat.le_succ n)).op ≫ α.app (op n) =
            α.app (op (n + 1)) ≫ Y.map (homOfLE (Nat.le_succ n)).op
          exact α.naturality _)

/-- Shifting the coefficient family is functorial in arbitrary sequence morphisms. -/
def sequentialCofreeShiftFunctor : (ℕᵒᵖ ⥤ C) ⥤ (ℕᵒᵖ ⥤ C) where
  obj := sequentialCofreeShift C
  map := sequentialCofreeShiftMap C
  map_id X := by
    ext ⟨n⟩
    cases n with
    | zero => exact (isZero_zero C).eq_of_src _ _
    | succ n => rfl
  map_comp α β := by
    ext ⟨n⟩
    cases n with
    | zero => simp [sequentialCofreeShiftMap]
    | succ n => rfl

/-- The second cofree term is the existing cofree envelope of the shifted coefficient family. -/
abbrev sequentialCofreeSecondFunctor : (ℕᵒᵖ ⥤ C) ⥤ (ℕᵒᵖ ⥤ C) :=
  sequentialCofreeShiftFunctor C ⋙ sequentialCofreeFunctor C

/-- The finite product of the original objects through n. -/
abbrev sequentialCofreeProduct (X : ℕᵒᵖ ⥤ C) (n : ℕ) : C :=
  ∏ᶜ fun i : Fin (n + 1) => X.obj (op i.val)

/-- The finite product of the shifted objects through n. -/
abbrev sequentialCofreeShiftProduct (X : ℕᵒᵖ ⥤ C) (n : ℕ) : C :=
  ∏ᶜ fun i : Fin (n + 1) => sequentialCofreeShiftObj C X i.val

/-- The finite difference matrix has a zero first coordinate and adjacent signed differences. -/
def sequentialCofreeDifferenceMatrix (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    sequentialCofreeProduct C X n ⟶ sequentialCofreeShiftProduct C X n :=
  Pi.lift (Fin.cases (0 : sequentialCofreeProduct C X n ⟶ (0 : C))
    (fun i : Fin n => Pi.π _ i.castSucc -
      Pi.π _ i.succ ≫ X.map (homOfLE (Nat.le_succ i.val)).op))

/-- The first coordinate of the finite difference matrix is zero. -/
@[reassoc (attr := simp)]
theorem sequentialCofreeDifferenceMatrix_π_zero (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    sequentialCofreeDifferenceMatrix C X n ≫ Pi.π _ (0 : Fin (n + 1)) = 0 := by
  simp only [sequentialCofreeDifferenceMatrix, Pi.lift_comp_π, Fin.cases_zero]

/-- Coordinate i + 1 of the finite difference is yᵢ − tᵢ yᵢ₊₁. -/
@[reassoc (attr := simp)]
theorem sequentialCofreeDifferenceMatrix_π_succ (X : ℕᵒᵖ ⥤ C) (n : ℕ) (i : Fin n) :
    sequentialCofreeDifferenceMatrix C X n ≫ Pi.π _ i.succ =
      Pi.π _ i.castSucc - Pi.π _ i.succ ≫ X.map (homOfLE (Nat.le_succ i.val)).op := by
  simp only [sequentialCofreeDifferenceMatrix, Pi.lift_comp_π, Fin.cases_succ]

/-- The original sequence maps determine the finite-product form of the cofree unit. -/
def sequentialCofreeUnitMatrix (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    X.obj (op n) ⟶ sequentialCofreeProduct C X n :=
  Pi.lift (fun i => X.map (homOfLE (Nat.le_of_lt_succ i.isLt)).op)

/-- The finite-product comparison carries the adjunction unit to its transition coordinates. -/
@[reassoc]
theorem sequentialCofreeUnit_stage_hom (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    ((sequentialCofreeUnit C).app X).app (op n) ≫
        (sequentialCofreePrefixIso C X n).hom = sequentialCofreeUnitMatrix C X n := by
  apply Pi.hom_ext
  intro i
  simpa only [Category.assoc, sequentialCofreeUnitMatrix, Pi.lift_comp_π] using
    sequentialCofreeUnit_app_π C X n i

/-- Two successive original transitions compose to the original map to the earlier index. -/
@[reassoc]
theorem sequentialCofreeOriginalMap_step (X : ℕᵒᵖ ⥤ C) (n : ℕ) (i : Fin n) :
    X.map (homOfLE (Nat.le_of_lt_succ i.succ.isLt)).op ≫
        X.map (homOfLE (Nat.le_succ i.val)).op =
      X.map (homOfLE (Nat.le_of_lt_succ i.castSucc.isLt)).op := by
  exact (X.map_comp
    (homOfLE (Nat.le_of_lt_succ i.succ.isLt)).op
    (homOfLE (Nat.le_succ i.val)).op).symm.trans
      (congrArg (fun f : op n ⟶ op i.val => X.map f) (Subsingleton.elim _ _))

/-- Adjacent differences vanish on the finite-product unit. -/
@[reassoc]
theorem sequentialCofreeUnitMatrix_difference (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    sequentialCofreeUnitMatrix C X n ≫ sequentialCofreeDifferenceMatrix C X n = 0 := by
  apply Pi.hom_ext
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Category.assoc, sequentialCofreeDifferenceMatrix_π_zero, comp_zero, zero_comp]
  · simp only [Category.assoc, sequentialCofreeDifferenceMatrix_π_succ,
      Preadditive.comp_sub, sequentialCofreeUnitMatrix, Pi.lift_comp_π,
      Pi.lift_comp_π_assoc, sequentialCofreeOriginalMap_step, sub_self, zero_comp]

/-- The signed finite difference, transported to the two existing cofree envelopes. -/
def sequentialCofreeDifferenceStage (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    ((sequentialCofreeFunctor C).obj X).obj (op n) ⟶
      ((sequentialCofreeSecondFunctor C).obj X).obj (op n) :=
  (sequentialCofreePrefixIso C X n).hom ≫ sequentialCofreeDifferenceMatrix C X n ≫
    (sequentialCofreePrefixIso C (sequentialCofreeShift C X) n).inv

/-- The first shifted coordinate of the transported difference is zero. -/
@[reassoc (attr := simp)]
theorem sequentialCofreeDifferenceStage_π_zero (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    sequentialCofreeDifferenceStage C X n ≫
        (sequentialCofreePrefixIso C (sequentialCofreeShift C X) n).hom ≫
          Pi.π _ (0 : Fin (n + 1)) = 0 := by
  simp only [sequentialCofreeDifferenceStage, Category.assoc, Iso.inv_hom_id_assoc,
    sequentialCofreeDifferenceMatrix_π_zero, comp_zero]

/-- The remaining coordinates are the original adjacent signed differences. -/
@[reassoc (attr := simp)]
theorem sequentialCofreeDifferenceStage_π_succ (X : ℕᵒᵖ ⥤ C) (n : ℕ) (i : Fin n) :
    sequentialCofreeDifferenceStage C X n ≫
        (sequentialCofreePrefixIso C (sequentialCofreeShift C X) n).hom ≫ Pi.π _ i.succ =
      (sequentialCofreePrefixIso C X n).hom ≫ Pi.π _ i.castSucc -
        (sequentialCofreePrefixIso C X n).hom ≫ Pi.π _ i.succ ≫
          X.map (homOfLE (Nat.le_succ i.val)).op := by
  simp only [sequentialCofreeDifferenceStage, Category.assoc, Iso.inv_hom_id_assoc,
    sequentialCofreeDifferenceMatrix_π_succ, Preadditive.comp_sub]

/-- The finite difference commutes with the cofree truncation maps. -/
theorem sequentialCofreeDifferenceStage_transition (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    ((sequentialCofreeFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op ≫
        sequentialCofreeDifferenceStage C X n =
      sequentialCofreeDifferenceStage C X (n + 1) ≫
        ((sequentialCofreeSecondFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op := by
  apply (cancel_mono (sequentialCofreePrefixIso C (sequentialCofreeShift C X) n).hom).1
  apply Pi.hom_ext
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Category.assoc, sequentialCofreeDifferenceStage_π_zero,
      sequentialCofreeTransition_π, sequentialCofreeDifferenceStage_π_zero,
      comp_zero, zero_comp]
  · simp only [Category.assoc, sequentialCofreeTransition_π]
    change _ = sequentialCofreeDifferenceStage C X (n + 1) ≫
      (sequentialCofreePrefixIso C (sequentialCofreeShift C X) (n + 1)).hom ≫
        Pi.π _ i.castSucc.succ
    simp only [Category.assoc, sequentialCofreeDifferenceStage_π_succ,
      Preadditive.comp_sub, sequentialCofreeTransition_π,
      sequentialCofreeTransition_π_assoc]

/-- The difference is a morphism between the two cofree inverse sequences. -/
def sequentialCofreeDifference (X : ℕᵒᵖ ⥤ C) :
    (sequentialCofreeFunctor C).obj X ⟶ (sequentialCofreeSecondFunctor C).obj X :=
  NatTrans.ofOpSequence (sequentialCofreeDifferenceStage C X)
    (sequentialCofreeDifferenceStage_transition C X)

/-- Every component of the adjunction unit is killed by the cofree difference. -/
theorem sequentialCofreeUnit_stage_difference (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    ((sequentialCofreeUnit C).app X).app (op n) ≫
      sequentialCofreeDifferenceStage C X n = 0 := by
  apply (cancel_mono (sequentialCofreePrefixIso C (sequentialCofreeShift C X) n).hom).1
  calc
    _ = (((sequentialCofreeUnit C).app X).app (op n) ≫
        (sequentialCofreePrefixIso C X n).hom) ≫
          sequentialCofreeDifferenceMatrix C X n := by
      simp only [sequentialCofreeDifferenceStage, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    _ = 0 := by
      rw [sequentialCofreeUnit_stage_hom, sequentialCofreeUnitMatrix_difference]
    _ = _ := by simp only [zero_comp]

/-- The unit followed by the difference is zero as a morphism of inverse sequences. -/
@[reassoc (attr := simp)]
theorem sequentialCofreeUnit_difference (X : ℕᵒᵖ ⥤ C) :
    (sequentialCofreeUnit C).app X ≫ sequentialCofreeDifference C X = 0 := by
  ext ⟨n⟩
  exact sequentialCofreeUnit_stage_difference C X n

/-- Cofree coefficient maps act componentwise under the finite-prefix comparisons. -/
@[reassoc]
theorem sequentialCofreeMap_stage_π {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) (n : ℕ)
    (i : Fin (n + 1)) :
    ((sequentialCofreeFunctor C).map α).app (op n) ≫
        (sequentialCofreePrefixIso C Y n).hom ≫ Pi.π _ i =
      (sequentialCofreePrefixIso C X n).hom ≫ Pi.π _ i ≫ α.app (op i.val) := by
  have h := congr_app (sequentialDiscreteInclusion.ranCounit.naturality
    (whiskerLeft sequentialDiscreteInclusion α)) (Discrete.mk (op i.val))
  change ((sequentialCofreeFunctor C).map α).app (op i.val) ≫
      (sequentialDiscreteInclusion.ranCounit.app
        (sequentialDiscreteInclusion ⋙ Y)).app (Discrete.mk (op i.val)) =
    (sequentialDiscreteInclusion.ranCounit.app
      (sequentialDiscreteInclusion ⋙ X)).app (Discrete.mk (op i.val)) ≫
        α.app (op i.val) at h
  rw [sequentialCofreePrefixIso_hom_π, sequentialCofreePrefixIso_hom_π_assoc,
    ← Category.assoc, ← ((sequentialCofreeFunctor C).map α).naturality,
    Category.assoc, h]

/-- The signed difference is natural in every morphism of inverse sequences. -/
@[reassoc]
theorem sequentialCofreeDifference_naturality {X Y : ℕᵒᵖ ⥤ C} (α : X ⟶ Y) :
    (sequentialCofreeFunctor C).map α ≫ sequentialCofreeDifference C Y =
      sequentialCofreeDifference C X ≫ (sequentialCofreeSecondFunctor C).map α := by
  ext ⟨n⟩
  apply (cancel_mono (sequentialCofreePrefixIso C (sequentialCofreeShift C Y) n).hom).1
  apply Pi.hom_ext
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Category.assoc, sequentialCofreeDifferenceStage_π_zero,
      sequentialCofreeMap_stage_π, sequentialCofreeDifferenceStage_π_zero_assoc,
      comp_zero, zero_comp]
  · change ((sequentialCofreeFunctor C).map α).app (op n) ≫
      sequentialCofreeDifferenceStage C Y n ≫
        (sequentialCofreePrefixIso C (sequentialCofreeShift C Y) n).hom ≫ Pi.π _ i.succ =
      sequentialCofreeDifferenceStage C X n ≫
        ((sequentialCofreeFunctor C).map (sequentialCofreeShiftMap C α)).app (op n) ≫
          (sequentialCofreePrefixIso C (sequentialCofreeShift C Y) n).hom ≫ Pi.π _ i.succ
    simp only [Category.assoc, sequentialCofreeDifferenceStage_π_succ,
      Preadditive.comp_sub, sequentialCofreeMap_stage_π,
      sequentialCofreeMap_stage_π_assoc, sequentialCofreeDifferenceStage_π_succ_assoc,
      Preadditive.sub_comp]
    change _ = _ - (sequentialCofreePrefixIso C X n).hom ≫ Pi.π _ i.succ ≫
      X.map (homOfLE (Nat.le_succ i.val)).op ≫ α.app (op i.val)
    rw [α.naturality]

/-- The cofree differences form a natural transformation between the two cofree functors. -/
def sequentialCofreeDifferenceNatTrans :
    sequentialCofreeFunctor C ⟶ sequentialCofreeSecondFunctor C where
  app := sequentialCofreeDifference C
  naturality _ _ α := sequentialCofreeDifference_naturality C α

end CategoryTheory.Limits
