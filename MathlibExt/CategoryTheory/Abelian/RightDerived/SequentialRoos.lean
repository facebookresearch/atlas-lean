/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialLimit
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Tactic.FinCases

/-!
# The coefficient-natural sequential Roos exact sequence

The four objects are the actual chosen limit, the original product twice,
and the actual first right-derived limit. Its three maps are the original
limit projection, the original standard difference, and the derived
quotient constructed from an injective resolution. The two middle
exactness statements and the endpoint mono/epi laws retain these maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

def sequentialRoos (A : ℕᵒᵖ ⥤ C) : ComposableArrows C 3 :=
  ComposableArrows.mk₃ (sequentialLimitToProduct A) (sequentialDifference A)
    (sequentialRightDerivedOneπ A)

theorem sequentialRoos_exact (A : ℕᵒᵖ ⥤ C) : (sequentialRoos A).Exact where
  zero i hi := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact sequentialLimitToProduct_comp_difference A
    · exact sequentialDifference_rightDerivedOneπ_zero A
  exact i hi := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact sequentialLimitShortComplex_exact A
    · exact sequentialRightDerivedOneShortComplex_exact A

instance sequentialRoos_first_mono (A : ℕᵒᵖ ⥤ C) :
    Mono ((sequentialRoos A).map' 0 1) := by
  change Mono (sequentialLimitToProduct A)
  infer_instance

instance sequentialRoos_last_epi (A : ℕᵒᵖ ⥤ C) :
    Epi ((sequentialRoos A).map' 2 3) := by
  change Epi (sequentialRightDerivedOneπ A)
  infer_instance

def sequentialRoosMap {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) : sequentialRoos A ⟶ sequentialRoos B :=
  ComposableArrows.homMk₃ (limMap a) (sequentialProductMap a) (sequentialProductMap a)
    (((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map a)
    (sequentialLimitToProduct_naturality a)
    (sequentialDifference_naturality a).symm
    (sequentialRightDerivedOneπ_naturality a).symm

@[simp]
theorem sequentialRoosMap_app_zero {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    (sequentialRoosMap a).app 0 = limMap a := rfl

@[simp]
theorem sequentialRoosMap_app_one {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    (sequentialRoosMap a).app 1 = sequentialProductMap a := rfl

@[simp]
theorem sequentialRoosMap_app_two {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    (sequentialRoosMap a).app 2 = sequentialProductMap a := rfl

@[simp]
theorem sequentialRoosMap_app_three {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    (sequentialRoosMap a).app 3 = ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map a := rfl

@[simp]
theorem sequentialRoosMap_id (A : ℕᵒᵖ ⥤ C) : sequentialRoosMap (𝟙 A) = 𝟙 _ := by
  ext i
  fin_cases i
  · change (lim (J := ℕᵒᵖ) (C := C)).map (𝟙 A) = 𝟙 _
    exact Functor.map_id _ _
  · exact sequentialProductMap_id A
  · exact sequentialProductMap_id A
  · exact Functor.map_id _ _

@[reassoc]
theorem sequentialRoosMap_comp {A B D : ℕᵒᵖ ⥤ C} (a : A ⟶ B) (b : B ⟶ D) :
    sequentialRoosMap (a ≫ b) = sequentialRoosMap a ≫ sequentialRoosMap b := by
  ext i
  fin_cases i
  · exact Functor.map_comp _ _ _
  · exact (sequentialProductMap_comp a b).symm
  · exact (sequentialProductMap_comp a b).symm
  · exact Functor.map_comp _ _ _

def sequentialRoosFunctor : (ℕᵒᵖ ⥤ C) ⥤ ComposableArrows C 3 where
  obj := sequentialRoos
  map := sequentialRoosMap
  map_id := sequentialRoosMap_id
  map_comp := sequentialRoosMap_comp

@[reassoc]
theorem sequentialRoos_limit_projection (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialRoos A).map' 0 1 ≫ Pi.π (fun n : ℕ => A.obj (op n)) n =
      limit.π A (op n) :=
  sequentialLimitToProduct_π A n

@[reassoc]
theorem sequentialRoos_difference_projection (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialRoos A).map' 1 2 ≫ Pi.π (fun n : ℕ => A.obj (op n)) n =
      Pi.π (fun n : ℕ => A.obj (op n)) n -
        Pi.π (fun n : ℕ => A.obj (op n)) (n + 1) ≫
          A.map (homOfLE (Nat.le_succ n)).op :=
  sequentialDifference_π A n

def sequentialRoos_cokernel_isColimit (A : ℕᵒᵖ ⥤ C) :
    IsColimit (CokernelCofork.ofπ ((sequentialRoos A).map' 2 3)
      (show (sequentialRoos A).map' 1 2 ≫ (sequentialRoos A).map' 2 3 = 0 from
        (sequentialRoos_exact A).toIsComplex.zero 1)) :=
  sequentialRightDerivedOneπ_isCokernel A

end CategoryTheory.Limits
