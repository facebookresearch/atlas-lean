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
# Injectivity of factor selection on wide pullbacks of higher tuples

On a fixed base that admits a source tuple, an omitted factor must have a
unique lift for factor selection to be injective. Bases outside the source
image impose no condition.
-/

public section

namespace CategoryTheory.higherInfinitesimalsTuple

open Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

private theorem injective_factorLift_iff {I J B : Type} {X : I → Type}
    {f : ∀ i, X i ⟶ B} (choose : J → I)
    (s : WidePullbackCone f) (hs : IsLimit s)
    (t : WidePullbackCone (fun j ↦ f (choose j))) (ht : IsLimit t)
    (m : s.pt ⟶ t.pt) (mb : m ≫ t.base = s.base)
    (mp : ∀ j, m ≫ t.π j = s.π (choose j)) :
    Function.Injective (fun x ↦ m x) ↔
      ∀ (x : s.pt) (i : I), (∀ j, choose j ≠ i) →
        Subsingleton {z : X i // f i z = s.base x} := by
  have point_ext {x y : s.pt} (hb : s.base x = s.base y)
      (hp : ∀ i, s.π i x = s.π i y) : x = y := by
    let a : PUnit ⟶ s.pt := ↾fun _ ↦ x
    let b : PUnit ⟶ s.pt := ↾fun _ ↦ y
    have h : a = b := WidePullbackCone.IsLimit.hom_ext hs
      (ConcreteCategory.hom_ext _ _ (fun _ ↦ hb))
      (fun i ↦ ConcreteCategory.hom_ext _ _ (fun _ ↦ hp i))
    exact ConcreteCategory.congr_hom h PUnit.unit
  constructor
  · intro hinj x i hi
    classical
    have replace_eq (v : {z : X i // f i z = s.base x}) : v.val = s.π i x := by
      let factor (j : I) : X j :=
        if h : i = j then cast (congrArg X h) v.val else s.π j x
      have overBase {j : I} (h : i = j) : f j (cast (congrArg X h) v.val) = s.base x := by
        cases h
        exact v.property
      have factor_base (j : I) : f j (factor j) = s.base x := by
        unfold factor
        split
        · rename_i h
          exact overBase h
        · exact ConcreteCategory.congr_hom (s.condition j) x
      have kept (j : J) : factor (choose j) = s.π (choose j) x := by
        unfold factor
        rw [dite_eq_right (Ne.symm (hi j))]
      have changed : factor i = v.val := by
        unfold factor
        rw [dite_eq_left rfl]
        rfl
      let a : PUnit ⟶ B := ↾fun _ ↦ s.base x
      let z (j : I) : PUnit ⟶ X j := ↾fun _ ↦ factor j
      have hz (j : I) : z j ≫ f j = a :=
        ConcreteCategory.hom_ext _ _ (fun _ ↦ factor_base j)
      let l := WidePullbackCone.IsLimit.lift hs a z hz
      have h : l ≫ m = (↾fun _ : PUnit ↦ m x) := by
        apply WidePullbackCone.IsLimit.hom_ext ht
        · rw [Category.assoc, mb, WidePullbackCone.IsLimit.lift_base hs a z hz]
          exact ConcreteCategory.hom_ext _ _ (fun _ ↦ (ConcreteCategory.congr_hom mb x).symm)
        · intro j
          rw [Category.assoc, mp j, WidePullbackCone.IsLimit.lift_π hs a z hz]
          exact ConcreteCategory.hom_ext _ _ (fun _ ↦
            (kept j).trans (ConcreteCategory.congr_hom (mp j) x).symm)
      have hx : l PUnit.unit = x := hinj (ConcreteCategory.congr_hom h PUnit.unit)
      have read := ConcreteCategory.congr_hom
        (WidePullbackCone.IsLimit.lift_π hs a z hz i) PUnit.unit
      change s.π i (l PUnit.unit) = factor i at read
      rw [hx, changed] at read
      exact read.symm
    exact ⟨fun v w ↦ Subtype.ext ((replace_eq v).trans (replace_eq w).symm)⟩
  · intro h x y hxy
    have hb : s.base x = s.base y :=
      (ConcreteCategory.congr_hom mb x).symm.trans
        ((congrArg (fun z : t.pt ↦ t.base z) hxy).trans (ConcreteCategory.congr_hom mb y))
    apply point_ext hb
    intro i
    by_cases hi : ∃ j, choose j = i
    · obtain ⟨j, rfl⟩ := hi
      exact (ConcreteCategory.congr_hom (mp j) x).symm.trans
        ((congrArg (fun z : t.pt ↦ t.π j z) hxy).trans (ConcreteCategory.congr_hom (mp j) y))
    · let v : {z : X i // f i z = s.base x} :=
        ⟨s.π i x, ConcreteCategory.congr_hom (s.condition i) x⟩
      let w : {z : X i // f i z = s.base x} :=
        ⟨s.π i y, (ConcreteCategory.congr_hom (s.condition i) y).trans hb.symm⟩
      exact congrArg Subtype.val ((h x i (fun j hj ↦ hi ⟨j, hj⟩)).allEq v w)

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

/-- The native selection is injective iff every omitted factor has at most one tuple over
any base realized by a source point. The criterion makes no assertion over other bases. -/
theorem injective_widePullbackTupleFactorMap_iff
    (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)
    (t : WidePullbackCone (fun j ↦ map k n (f (choose j)))) (ht : IsLimit t) :
    Function.Injective (fun x ↦ widePullbackTupleFactorMap f choose k n s t ht x) ↔
      ∀ (x : s.pt) (i : I), (∀ j, choose j ≠ i) →
        Subsingleton {z : higherInfinitesimalsTuple (R i).X k n //
          map k n (f i) z = WidePullbackCone.base s x} :=
  injective_factorLift_iff choose s hs t ht (widePullbackTupleFactorMap f choose k n s t ht)
    (widePullbackTupleFactorMap_base f choose k n s t ht)
    (widePullbackTupleFactorMap_π f choose k n s t ht)

end CategoryTheory.higherInfinitesimalsTuple
