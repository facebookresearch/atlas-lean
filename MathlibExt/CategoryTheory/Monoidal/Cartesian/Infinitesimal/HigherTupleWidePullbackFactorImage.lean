/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorSelection
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# The image of factor selection on wide pullbacks of higher tuples

A target point lifts exactly when repeated selections give the same tuple after
transport and every omitted factor admits a tuple over the target point's base.
The base is present even when no factors are selected.
-/

public section

namespace CategoryTheory.higherInfinitesimalsTuple

open Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

private theorem mem_range_factorLift {I J B : Type} {X : I → Type}
    {f : ∀ i, X i ⟶ B} (choose : J → I)
    (s : WidePullbackCone f) (hs : IsLimit s)
    (t : WidePullbackCone (fun j ↦ f (choose j))) (ht : IsLimit t)
    (m : s.pt ⟶ t.pt) (mb : m ≫ t.base = s.base)
    (mp : ∀ j, m ≫ t.π j = s.π (choose j)) (y : t.pt) :
    y ∈ Set.range (fun x ↦ m x) ↔
      (∀ j j' (h : choose j = choose j'), cast (congrArg X h) (t.π j y) = t.π j' y) ∧
        (∀ i, (∀ j, choose j ≠ i) → t.base y ∈ Set.range (fun x ↦ f i x)) := by
  constructor
  · rintro ⟨x, rfl⟩
    have readBase : t.base (m x) = s.base x := ConcreteCategory.congr_hom mb x
    have readFactor (j : J) : t.π j (m x) = s.π (choose j) x :=
      ConcreteCategory.congr_hom (mp j) x
    have transport {i i' : I} (h : i = i') :
        cast (congrArg X h) (s.π i x) = s.π i' x := by cases h; rfl
    refine ⟨fun j j' h ↦ ?_, fun i _ ↦ ?_⟩
    · rw [readFactor j, readFactor j', transport h]
    · exact ⟨s.π i x, (ConcreteCategory.congr_hom (s.condition i) x).trans readBase.symm⟩
  · rintro ⟨repeat_eq, omitted⟩
    classical
    have overBase (j : J) : f (choose j) (t.π j y) = t.base y :=
      ConcreteCategory.congr_hom (t.condition j) y
    have transport {i i' : I} (h : i = i') (x : X i) :
        f i' (cast (congrArg X h) x) = f i x := by cases h; rfl
    let factor (i : I) : X i :=
      if h : ∃ j, choose j = i then
        cast (congrArg X h.choose_spec) (t.π h.choose y)
      else
        (omitted i (fun j hj ↦ h ⟨j, hj⟩)).choose
    have factor_base (i : I) : f i (factor i) = t.base y := by
      unfold factor
      split
      · rename_i h
        exact (transport h.choose_spec _).trans (overBase h.choose)
      · rename_i h
        exact (omitted i (fun j hj ↦ h ⟨j, hj⟩)).choose_spec
    have factor_read (j : J) : factor (choose j) = t.π j y := by
      unfold factor
      split
      · rename_i h
        exact repeat_eq h.choose j h.choose_spec
      · rename_i h
        exact (h ⟨j, rfl⟩).elim
    let a : PUnit ⟶ B := ↾fun _ ↦ t.base y
    let z (i : I) : PUnit ⟶ X i := ↾fun _ ↦ factor i
    have hz (i : I) : z i ≫ f i = a :=
      ConcreteCategory.hom_ext _ _ (fun _ ↦ factor_base i)
    let l := WidePullbackCone.IsLimit.lift hs a z hz
    refine ⟨l PUnit.unit, ?_⟩
    have hlt : l ≫ m = (↾fun _ : PUnit ↦ y) := by
      apply WidePullbackCone.IsLimit.hom_ext ht
      · rw [Category.assoc, mb, WidePullbackCone.IsLimit.lift_base hs a z hz]
        rfl
      · intro j
        rw [Category.assoc, mp j, WidePullbackCone.IsLimit.lift_π hs a z hz]
        exact ConcreteCategory.hom_ext _ _ (fun _ ↦ factor_read j)
    exact ConcreteCategory.congr_hom hlt PUnit.unit

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {I J : Type} {A : CommRingObjCat (Type)} {R : I → CommRingObjCat (Type)}
  (f : ∀ i, R i ⟶ A) (choose : J → I) (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTupleEqualizer[A.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]

/-- A tuple in the target wide pullback lies in the range of native factor selection iff
its repeated positions agree after transport and every omitted factor has a native lift
of its base tuple. For an empty target family, the second condition tests every factor. -/
theorem mem_range_widePullbackTupleFactorMap_iff
    (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)
    (t : WidePullbackCone (fun j ↦ map k n (f (choose j)))) (ht : IsLimit t) (y : t.pt) :
    y ∈ Set.range (fun x ↦ widePullbackTupleFactorMap f choose k n s t ht x) ↔
      (∀ j j' (h : choose j = choose j'),
        cast (congrArg (fun i ↦ higherInfinitesimalsTuple (R i).X k n) h)
          (WidePullbackCone.π t j y) = WidePullbackCone.π t j' y) ∧
      (∀ i, (∀ j, choose j ≠ i) →
        WidePullbackCone.base t y ∈ Set.range (fun x ↦ map k n (f i) x)) :=
  mem_range_factorLift choose s hs t ht (widePullbackTupleFactorMap f choose k n s t ht)
    (widePullbackTupleFactorMap_base f choose k n s t ht)
    (widePullbackTupleFactorMap_π f choose k n s t ht) y

end CategoryTheory.higherInfinitesimalsTuple
