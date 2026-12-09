/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelection
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-! Repeating two selected labels does not recover an omitted third coordinate. Two
order-two tuples with different omitted coordinates have the same selection. -/

noncomputable section

open CategoryTheory MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSelectionNonmonicTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev T := 𝟙_ Type
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 2 n
private def values (second : Bool) : Fin 3 → R := ![3, 9, if second then 12 else 6]
private def entry (second : Bool) (i : Fin 3) : T ⟶ R := ↾fun _ ↦ values second i

private theorem words (second : Bool) (w : Fin 3 → Fin 3) : (∏ j, entry second (w j)) = 0 := by
  rw [Fin.prod_univ_three]
  apply ConcreteCategory.hom_ext
  intro t
  change values second (w 0) * values second (w 1) * values second (w 2) = 0
  exact (by decide : ∀ b i j k, values b i * values b j * values b k = 0)
    second (w 0) (w 1) (w 2)

private def point (second : Bool) : T ⟶ D 3 := lift R 2 3 (entry second) (words second)
private def labels : Fin 4 → Fin 3 := ![1, 0, 0, 1]
private abbrev selection : D 3 ⟶ D 4 := select R 2 labels

private def readAt {n : ℕ} (p : T ⟶ D n) (i : Fin n) : R := (p ≫ coord R 2 n i) PUnit.unit

private theorem read_point (second : Bool) (i : Fin 3) :
    readAt (point second) i = values second i :=
  ConcreteCategory.congr_hom (lift_coord R 2 3 (entry second) (words second) i) PUnit.unit

private theorem read_selection (second : Bool) (i : Fin 4) :
    readAt (point second ≫ selection) i = values second (labels i) := by
  unfold readAt
  rw [Category.assoc, select_coord]
  exact read_point second (labels i)

example : readAt (point false) 2 = 6 ∧ readAt (point true) 2 = 12 := by
  rw [read_point, read_point]
  decide

example (second : Bool) :
    (readAt (point second ≫ selection) 0, readAt (point second ≫ selection) 1,
      readAt (point second ≫ selection) 2, readAt (point second ≫ selection) 3) = (9, 3, 3, 9) := by
  simp only [read_selection]
  cases second <;> decide

private theorem distinct : point false ≠ point true := by
  intro h
  have e := congrArg (fun p : T ⟶ D 3 ↦ readAt p 2) h
  rw [read_point, read_point] at e
  exact (by decide : values false 2 ≠ values true 2) e

private theorem collision : point false ≫ selection = point true ≫ selection := by
  apply higherInfinitesimalsTuple.hom_ext R 2 4
  intro i
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  change readAt (point false ≫ selection) i = readAt (point true ≫ selection) i
  rw [read_selection, read_selection]
  exact (by decide : ∀ j, values false (labels j) = values true (labels j)) i

example : ¬ Mono selection := by
  intro monoSelection
  let _ : Mono selection := monoSelection
  exact distinct ((cancel_mono selection).mp collision)

example : ¬ ∃ back : D 4 ⟶ D 3, selection ≫ back = 𝟙 (D 3) := by
  rintro ⟨back, leftInverse⟩
  have e := congrArg (fun p : T ⟶ D 4 ↦ p ≫ back) collision
  rw [Category.assoc, Category.assoc, leftInverse, Category.comp_id, Category.comp_id] at e
  exact distinct e

end HigherTupleSelectionNonmonicTest
