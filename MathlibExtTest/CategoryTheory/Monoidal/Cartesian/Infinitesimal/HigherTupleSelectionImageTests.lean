/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelectionImage
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-!
# Repeated coordinates in the image of selection

Modulo eight, the admissible source `(2,6,0)` selects to `(2,6,2)` and retains a
nonzero mixed product. The admissible tuple `(2,6,4)` cannot be selected along
the same labels. Selecting no labels has an actual preimage as well.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSelectionImageTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 8
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 2 n
private def labels : Fin 3 → Fin 3 := ![0, 1, 0]
private def original : Fin 3 → R := ![2, 6, 0]
private def consistent : Fin 3 → R := ![2, 6, 2]
private def conflicting : Fin 3 → R := ![2, 6, 4]

private def point (a : Fin 3 → R) (ha : ∀ w : Fin 3 → Fin 3, (∏ j, a (w j)) = 0) :
    PUnit ⟶ D 3 := lift R 2 3 (fun i ↦ ↾fun _ ↦ a i) (fun w ↦ by
  apply ConcreteCategory.ext_apply
  intro t
  rw [Fin.prod_univ_three]
  have h := ha w
  rw [Fin.prod_univ_three] at h
  exact h)

private theorem originalWords : ∀ w : Fin 3 → Fin 3, (∏ j, original (w j)) = 0 := by decide
private theorem consistentWords : ∀ w : Fin 3 → Fin 3, (∏ j, consistent (w j)) = 0 := by decide
private theorem conflictingWords : ∀ w : Fin 3 → Fin 3, (∏ j, conflicting (w j)) = 0 := by decide

private def read (z : PUnit ⟶ D 3) (i : Fin 3) : R := (z ≫ coord R 2 3 i) PUnit.unit

private theorem read_point (a : Fin 3 → R) (ha : ∀ w : Fin 3 → Fin 3, (∏ j, a (w j)) = 0)
    (i : Fin 3) : read (point a ha) i = a i :=
  ConcreteCategory.congr_hom (lift_coord R 2 3 (fun j ↦ ↾fun _ ↦ a j) _ i) PUnit.unit

private theorem select_read (x : PUnit ⟶ D 3) (i : Fin 3) :
    read (x ≫ select R 2 labels) i = read x (labels i) := by
  unfold read
  rw [Category.assoc, select_coord]

private abbrev source := point original originalWords
private abbrev target := point consistent consistentWords
private abbrev bad := point conflicting conflictingWords

/-- The chosen native source lifts the repeated selection; its omitted label is zero. -/
example : source ≫ select R 2 labels = target := by
  apply higherInfinitesimalsTuple.hom_ext R 2 3
  intro i
  apply ConcreteCategory.ext_apply
  intro t
  cases t
  change read (source ≫ select R 2 labels) i = read target i
  rw [select_read, read_point, read_point]
  exact (by decide : ∀ j, original (labels j) = consistent j) i

/-- The actual selected coordinates retain a nonzero mixed product. -/
example : read (source ≫ select R 2 labels) 0 = 2 ∧
    read (source ≫ select R 2 labels) 1 = 6 ∧
    read (source ≫ select R 2 labels) 2 = 2 ∧
    read (source ≫ select R 2 labels) 0 * read (source ≫ select R 2 labels) 1 = 4 ∧
    read source 2 = 0 := by
  simp only [select_read, read_point]
  decide

/-- The conflicting tuple is an actual target point, but selection cannot produce it. -/
example : ¬ ∃ x : PUnit ⟶ D 3, x ≫ select R 2 labels = bad := by
  rintro ⟨x, hx⟩
  have he : read (x ≫ select R 2 labels) 0 = read (x ≫ select R 2 labels) 2 := by
    rw [select_read, select_read]
    rfl
  rw [hx, read_point, read_point] at he
  exact (by decide : conflicting 0 ≠ conflicting 2) he

private def emptyTarget : PUnit ⟶ D 0 :=
  lift R 2 0 (fun i ↦ i.elim0) (fun w ↦ (w 0).elim0)

/-- The empty target is the native selection of the same, nonzero source point. -/
example : source ≫ select R 2 (fun i : Fin 0 ↦ (i.elim0 : Fin 3)) = emptyTarget :=
  higherInfinitesimalsTuple.hom_ext R 2 0 fun i ↦ i.elim0

end HigherTupleSelectionImageTests
