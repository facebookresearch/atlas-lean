/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelectionInjectiveSurjective
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-!
# Omitted and repeated labels modulo eight

Omitting the third coordinate makes two distinct order-two source tuples agree,
although the selected coordinates have a nonzero mixed product. A repeated label
instead excludes a target whose two coordinates at that label differ.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSelectionInjectiveSurjectiveTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 8
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 2 n
private abbrev T := PUnit

private def omitThird : Fin 2 → Fin 3 := ![1, 0]
private def repeatSecond : Fin 3 → Fin 3 := ![1, 0, 1]
private def input : Fin 3 → R := ![2, 6, 0]
private def changed : Fin 3 → R := ![2, 6, 4]
private def conflict : Fin 3 → R := ![6, 2, 4]

private def point (a : Fin 3 → R) (ha : ∀ w : Fin 3 → Fin 3, (∏ j, a (w j)) = 0) :
    T ⟶ D 3 := lift R 2 3 (fun i ↦ ↾fun _ ↦ a i) (fun w ↦ by
  apply ConcreteCategory.ext_apply
  intro t
  rw [Fin.prod_univ_three]
  have h := ha w
  rw [Fin.prod_univ_three] at h
  exact h)

private theorem inputWords : ∀ w : Fin 3 → Fin 3, (∏ j, input (w j)) = 0 := by decide
private theorem changedWords : ∀ w : Fin 3 → Fin 3, (∏ j, changed (w j)) = 0 := by decide
private theorem conflictWords : ∀ w : Fin 3 → Fin 3, (∏ j, conflict (w j)) = 0 := by decide

private abbrev x := point input inputWords
private abbrev y := point changed changedWords
private abbrev bad := point conflict conflictWords

private def read {n : ℕ} (z : T ⟶ D n) (i : Fin n) : R := (z ≫ coord R 2 n i) PUnit.unit

private theorem read_point (a : Fin 3 → R) (ha : ∀ w : Fin 3 → Fin 3, (∏ j, a (w j)) = 0)
    (i : Fin 3) : read (point a ha) i = a i :=
  ConcreteCategory.congr_hom (lift_coord R 2 3 (fun j ↦ ↾fun _ ↦ a j) _ i) PUnit.unit

private theorem read_select {m n : ℕ} (f : Fin m → Fin n) (z : T ⟶ D n) (i : Fin m) :
    read (z ≫ select R 2 f) i = read z (f i) := by
  unfold read
  rw [Category.assoc, select_coord]

/-- Omitting a label leaves the actual selected mixed product nonzero, but loses a coordinate. -/
example : read (x ≫ select R 2 omitThird) 0 = 6 ∧
    read (x ≫ select R 2 omitThird) 1 = 2 ∧
    read (x ≫ select R 2 omitThird) 0 * read (x ≫ select R 2 omitThird) 1 = 4 ∧
    read x 2 = 0 ∧ read y 2 = 4 := by
  simp only [read_select, read_point]
  decide

example : x ≠ y ∧ x ≫ select R 2 omitThird = y ≫ select R 2 omitThird := by
  constructor
  · intro h
    have hc := congrArg (fun z : T ⟶ D 3 ↦ read z 2) h
    rw [read_point, read_point] at hc
    exact (by decide : input 2 ≠ changed 2) hc
  · apply higherInfinitesimalsTuple.hom_ext R 2 2
    intro i
    apply ConcreteCategory.ext_apply
    intro t
    cases t
    change read (x ≫ select R 2 omitThird) i = read (y ≫ select R 2 omitThird) i
    rw [read_select, read_select, read_point, read_point]
    exact (by decide : ∀ j, input (omitThird j) = changed (omitThird j)) i

/-- An admissible target with unequal coordinates on the repeated label has no preimage. -/
example : ¬ ∃ z : T ⟶ D 3, z ≫ select R 2 repeatSecond = bad := by
  rintro ⟨z, hz⟩
  have h : read (z ≫ select R 2 repeatSecond) 0 = read (z ≫ select R 2 repeatSecond) 2 := by
    rw [read_select, read_select]
    rfl
  rw [hz, read_point, read_point] at h
  exact (by decide : conflict 0 ≠ conflict 2) h

private def scalar : T ⟶ higherInfinitesimals R 2 :=
  higherInfinitesimals.lift R 2 (↾fun _ ↦ (2 : R)) (by
    apply ConcreteCategory.ext_apply
    intro t
    change (2 : R) * 2 * 2 = 0
    decide)

private theorem scalar_ne : scalar ≫ higherInfinitesimals.ι R 2 ≠ 0 := by
  intro h
  have hc : scalar ≫ higherInfinitesimals.ι R 2 = (↾fun _ ↦ (2 : R)) := by
    unfold scalar
    rw [higherInfinitesimals.lift_ι]
  have hv := ConcreteCategory.congr_hom hc PUnit.unit
  rw [h] at hv
  exact (by decide : (0 : R) ≠ 2) hv

example : ¬ Function.Injective (fun z : T ⟶ D 3 ↦ z ≫ select R 2 omitThird) := by
  intro h
  obtain ⟨i, hi⟩ := (injective_select_iff_surjective R 2 scalar scalar_ne omitThird).mp h 2
  exact (by decide : ∀ j, omitThird j ≠ 2) i hi

example : ¬ Function.Surjective (fun z : T ⟶ D 3 ↦ z ≫ select R 2 repeatSecond) := by
  intro h
  have hinj := (surjective_select_iff_injective R 2 scalar scalar_ne repeatSecond).mp h
  exact (by decide : (0 : Fin 3) ≠ 2) (hinj (show repeatSecond 0 = repeatSecond 2 from rfl))

/-- There is no repetition in the empty selector, so it surjects onto the empty tuple locus. -/
example : Function.Surjective
    (fun z : T ⟶ D 3 ↦ z ≫ select R 2 (fun i : Fin 0 ↦ (i.elim0 : Fin 3))) :=
  (surjective_select_iff_injective R 2 scalar scalar_ne _).mpr fun {i} ↦ i.elim0

private def emptyLabels (i : Fin 0) : Fin 3 := i.elim0

/-- The two distinct native source points agree after selecting no coordinates. -/
example : x ≠ y ∧ x ≫ select R 2 emptyLabels = y ≫ select R 2 emptyLabels := by
  constructor
  · intro h
    have hc := congrArg (fun z : T ⟶ D 3 ↦ read z 2) h
    rw [read_point, read_point] at hc
    exact (by decide : input 2 ≠ changed 2) hc
  · exact higherInfinitesimalsTuple.hom_ext R 2 0 fun i ↦ i.elim0

end HigherTupleSelectionInjectiveSurjectiveTests
