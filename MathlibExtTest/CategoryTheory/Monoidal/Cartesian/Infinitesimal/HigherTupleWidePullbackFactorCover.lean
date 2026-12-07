/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorCover
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Two overlapping selections of cubic-zero pairs in `ZMod 512` share a nonzero pair
in `ZMod 16`. The mixed products in the three factors differ. For a disjoint cover,
compatibility still compares the base pairs, although there are no shared factors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackFactorCoverTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Base := ZMod 16
private abbrev Factor := ZMod 512
private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev quotient : Factor →+* Base := ZMod.castHom (by decide : 16 ∣ 512) Base

private def internalQuotient : CommRingObjCat.mk Factor ⟶ CommRingObjCat.mk Base where
  hom := ↾fun x ↦ quotient x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ quotient.map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ quotient.map_add ab.1 ab.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ quotient.map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ quotient.map_mul ab.1 ab.2) }

private abbrev ringArrows (J : Type) (_ : J) := internalQuotient
private abbrev arrows (J : Type) := fun j ↦ map 2 2 (ringArrows J j)
private abbrev diagram (J : Type) :=
  WidePullbackShape.wideCospan (D Base) (fun _ : J ↦ D Factor) (arrows J)
private abbrev cone (J : Type) : WidePullbackCone (arrows J) := limit.cone (diagram J)
private abbrev limiting (J : Type) : IsLimit (cone J) := limit.isLimit _

private abbrev select {J K : Type} (choose : K → J) :=
  widePullbackTupleFactorMap (ringArrows J) choose 2 2 (cone J) (cone K) (limiting K)

private theorem select_base {J K : Type} (choose : K → J) :
    select choose ≫ (cone K).base = (cone J).base :=
  widePullbackTupleFactorMap_base _ _ _ _ _ _ _

private theorem select_factor {J K : Type} (choose : K → J) (j : K) :
    select choose ≫ (cone K).π j = (cone J).π (choose j) :=
  widePullbackTupleFactorMap_π _ _ _ _ _ _ _ j

private def point {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j k, a i * a j * a k = 0) : T ⟶ D S :=
  lift S 2 2 (fun i ↦ ↾fun _ ↦ a i) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ ha (word 0) (word 1) (word 2)))

private theorem point_coord {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j k, a i * a j * a k = 0) (j : Fin 2) :
    (point a ha ≫ coord S 2 2 j) PUnit.unit = a j :=
  ConcreteCategory.congr_hom (lift_coord S 2 2 _ _ j) PUnit.unit

private def baseValues : Fin 2 → Base := ![8, 0]
private def values : Fin 3 → Fin 2 → Factor := ![![8, 16], ![24, 16], ![8, 32]]
private theorem baseCubic : ∀ i j k, baseValues i * baseValues j * baseValues k = 0 := by decide
private theorem cubic : ∀ i j k l, values i j * values i k * values i l = 0 := by decide

private theorem point_over (a : Fin 2 → Factor) (b : Fin 2 → Base)
    (ha : ∀ i j k, a i * a j * a k = 0) (hb : ∀ i j k, b i * b j * b k = 0)
    (h : ∀ j, quotient (a j) = b j) : point a ha ≫ map 2 2 internalQuotient = point b hb := by
  apply hom_ext Base 2 2
  intro j
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [Category.assoc, map_coord, ← Category.assoc]
  change quotient ((point a ha ≫ coord Factor 2 2 j) PUnit.unit) = _
  rw [point_coord, point_coord]
  exact h j

private def selectedInput (Q : Set (Fin 3)) : T ⟶ (cone Q).pt :=
  WidePullbackCone.IsLimit.lift (limiting Q) (point baseValues baseCubic)
    (fun i ↦ point (values i) (cubic i)) (fun i ↦
      point_over _ _ _ _ ((by decide : ∀ i j, quotient (values i j) = baseValues j) i))

private theorem input_base (Q : Set (Fin 3)) :
    selectedInput Q ≫ (cone Q).base = point baseValues baseCubic :=
  WidePullbackCone.IsLimit.lift_base (limiting Q) _ _ _

private theorem input_factor (Q : Set (Fin 3)) (i : Q) :
    selectedInput Q ≫ (cone Q).π i = point (values i) (cubic i) :=
  WidePullbackCone.IsLimit.lift_π (limiting Q) _ _ _ i

private abbrev incl (Q : Set (Fin 3)) : Q → Fin 3 := Subtype.val
private abbrev left (L R : Set (Fin 3)) (i : (L ∩ R : Set (Fin 3))) : L := ⟨i, i.property.1⟩
private abbrev right (L R : Set (Fin 3)) (i : (L ∩ R : Set (Fin 3))) : R := ⟨i, i.property.2⟩

private theorem compatible (L R : Set (Fin 3)) :
    selectedInput L ≫ select (left L R) = selectedInput R ≫ select (right L R) := by
  apply WidePullbackCone.IsLimit.hom_ext (limiting (L ∩ R : Set (Fin 3)))
  · rw [Category.assoc, Category.assoc, select_base (left L R), select_base (right L R),
      input_base L, input_base R]
  · intro i
    rw [Category.assoc, Category.assoc, select_factor (left L R) i,
      select_factor (right L R) i, input_factor L, input_factor R]

private theorem pullbackCover (L R : Set (Fin 3)) (h : ∀ i, i ∈ L ∨ i ∈ R) :
    IsPullback (select (incl L)) (select (incl R)) (select (left L R)) (select (right L R)) :=
  widePullbackTupleFactorCover_isPullback (ringArrows (Fin 3)) 2 2 L R h
    (cone (Fin 3)) (limiting (Fin 3)) (cone L) (limiting L) (cone R) (limiting R)
    (cone (L ∩ R : Set (Fin 3))) (limiting (L ∩ R : Set (Fin 3)))

private def L : Set (Fin 3) := {i | i ≠ 2}
private def R : Set (Fin 3) := {i | i ≠ 0}
private theorem cover : ∀ i, i ∈ L ∨ i ∈ R := by
  intro i
  change i ≠ 2 ∨ i ≠ 0
  fin_cases i <;> decide

private abbrev lZero : L := ⟨0, by change (0 : Fin 3) ≠ 2; decide⟩
private abbrev lOne : L := ⟨1, by change (1 : Fin 3) ≠ 2; decide⟩
private abbrev rTwo : R := ⟨2, by change (2 : Fin 3) ≠ 0; decide⟩

private abbrev glued : T ⟶ (cone (Fin 3)).pt :=
  PullbackCone.IsLimit.lift (pullbackCover L R cover).isLimit
    (selectedInput L) (selectedInput R) (compatible L R)

private theorem gluedLeft : glued ≫ select (incl L) = selectedInput L :=
  PullbackCone.IsLimit.lift_fst (pullbackCover L R cover).isLimit _ _ _

private theorem gluedRight : glued ≫ select (incl R) = selectedInput R :=
  PullbackCone.IsLimit.lift_snd (pullbackCover L R cover).isLimit _ _ _

private def mixed (z : T ⟶ D Factor) : Factor :=
  (z ≫ coord Factor 2 2 0) PUnit.unit * (z ≫ coord Factor 2 2 1) PUnit.unit

/-- The two selected projections of the native pullback lift retain different mixed products. -/
example : mixed ((glued ≫ select (incl L)) ≫ (cone L).π lZero) = 128 ∧
    mixed ((glued ≫ select (incl R)) ≫ (cone R).π rTwo) = 256 := by
  rw [gluedLeft, gluedRight, input_factor L lZero, input_factor R rTwo]
  simp only [mixed, point_coord]
  decide

/-- The common factor and the base of the glued point retain their literal readings. -/
example : mixed (glued ≫ (cone (Fin 3)).π 1) = 384 ∧
    ((glued ≫ (cone (Fin 3)).base) ≫ coord Base 2 2 0) PUnit.unit = 8 := by
  have hp := select_factor (incl L) lOne
  have hf : glued ≫ (cone (Fin 3)).π 1 = point (values 1) (cubic 1) := calc
    _ = glued ≫ (select (incl L) ≫ (cone L).π lOne) := congrArg (glued ≫ ·) hp.symm
    _ = (glued ≫ select (incl L)) ≫ (cone L).π lOne := (Category.assoc _ _ _).symm
    _ = selectedInput L ≫ (cone L).π lOne := congrArg (· ≫ (cone L).π lOne) gluedLeft
    _ = _ := input_factor L lOne
  have hb : glued ≫ (cone (Fin 3)).base = point baseValues baseCubic := calc
    _ = glued ≫ (select (incl R) ≫ (cone R).base) := congrArg (glued ≫ ·) (select_base _).symm
    _ = (glued ≫ select (incl R)) ≫ (cone R).base := (Category.assoc _ _ _).symm
    _ = selectedInput R ≫ (cone R).base := congrArg (· ≫ (cone R).base) gluedRight
    _ = _ := input_base R
  rw [hf, hb]
  simp only [mixed, point_coord]
  decide

private def DisjointRight : Set (Fin 3) := {i | i = 2}
private theorem disjointCover : ∀ i, i ∈ L ∨ i ∈ DisjointRight := by
  intro i
  change i ≠ 2 ∨ i = 2
  exact (em (i = 2)).symm

private instance : IsEmpty ↥(L ∩ DisjointRight) :=
  ⟨fun i ↦ i.property.1 i.property.2⟩

private def otherBase : Fin 2 → Base := ![0, 8]
private def otherValue : Fin 2 → Factor := ![16, 8]
private theorem otherBaseCubic : ∀ i j k, otherBase i * otherBase j * otherBase k = 0 := by decide
private theorem otherCubic : ∀ i j k, otherValue i * otherValue j * otherValue k = 0 := by decide

private def mismatched : T ⟶ (cone DisjointRight).pt :=
  WidePullbackCone.IsLimit.lift (limiting DisjointRight) (point otherBase otherBaseCubic)
    (fun _ ↦ point otherValue otherCubic)
    (fun _ ↦ point_over _ _ _ _ (by decide))

private theorem mismatched_base :
    mismatched ≫ (cone DisjointRight).base = point otherBase otherBaseCubic :=
  WidePullbackCone.IsLimit.lift_base (limiting DisjointRight) _ _ _

/-- Although the intersection has no factors, its base projections read `8` and `0`. -/
example : ((selectedInput L ≫ select (left L DisjointRight) ≫
      (cone ↥(L ∩ DisjointRight)).base) ≫ coord Base 2 2 0) PUnit.unit = 8 ∧
    ((mismatched ≫ select (right L DisjointRight) ≫
      (cone ↥(L ∩ DisjointRight)).base) ≫ coord Base 2 2 0) PUnit.unit = 0 := by
  constructor
  · rw [select_base (left L DisjointRight), input_base L, point_coord]
    decide
  · rw [select_base (right L DisjointRight), mismatched_base, point_coord]
    decide

/-- Inputs with different bases cannot be glued even when no factors are shared. -/
example : ¬ ∃ z : T ⟶ (cone (Fin 3)).pt,
    z ≫ select (incl L) = selectedInput L ∧ z ≫ select (incl DisjointRight) = mismatched := by
  rintro ⟨z, hzL, hzR⟩
  have hL := congrArg (fun k ↦ k ≫ (cone L).base) hzL
  have hR := congrArg (fun k ↦ k ≫ (cone DisjointRight).base) hzR
  rw [Category.assoc, select_base (incl L), input_base L] at hL
  rw [Category.assoc, select_base (incl DisjointRight), mismatched_base] at hR
  have h := congrArg (fun k : T ⟶ D Base ↦ (k ≫ coord Base 2 2 0) PUnit.unit) (hL.symm.trans hR)
  rw [point_coord, point_coord] at h
  exact (by decide : (8 : Base) ≠ 0) h

example : IsPullback (select (incl L)) (select (incl DisjointRight))
    (select (left L DisjointRight)) (select (right L DisjointRight)) :=
  pullbackCover L DisjointRight disjointCover

end HigherTupleWidePullbackFactorCoverTests
