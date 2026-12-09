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

/-! Selecting from two coordinates to four and then to three retains a repeated source label.
Using a different third label in the second selection changes the mixed product. -/

noncomputable section

open CategoryTheory MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSelectionCompositionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev T := 𝟙_ Type
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 2 n
private def coeff (i : Fin 2) : R := if i = 0 then 3 else 9
private def entry (i : Fin 2) : T ⟶ R := ↾fun _ ↦ coeff i

private theorem words (w : Fin 3 → Fin 2) : (∏ j, entry (w j)) = 0 := by
  rw [Fin.prod_univ_three]
  apply ConcreteCategory.hom_ext
  intro t
  change coeff (w 0) * coeff (w 1) * coeff (w 2) = 0
  exact (by decide : ∀ i j k, coeff i * coeff j * coeff k = 0) (w 0) (w 1) (w 2)

private def point : T ⟶ D 2 := lift R 2 2 entry words
private def first : Fin 4 → Fin 2 := ![0, 0, 1, 1]
private def second : Fin 3 → Fin 4 := ![1, 2, 0]
private def other : Fin 3 → Fin 4 := ![1, 2, 3]

example : ¬ Function.Injective first := by
  intro h
  exact (by decide : (0 : Fin 4) ≠ 1) (h (show first 0 = first 1 from rfl))

private def successive : T ⟶ D 3 := point ≫ select R 2 first ≫ select R 2 second
private def combined : T ⟶ D 3 := point ≫ select R 2 (first ∘ second)
private def control : T ⟶ D 3 := point ≫ select R 2 first ≫ select R 2 other

private def readAt {n : ℕ} (p : T ⟶ D n) (j : Fin n) : R := (p ≫ coord R 2 n j) PUnit.unit

private theorem successive_read (j : Fin 3) : readAt successive j = coeff (first (second j)) := by
  unfold readAt successive point
  rw [Category.assoc, Category.assoc, select_coord, select_coord, lift_coord]
  rfl

private theorem combined_read (j : Fin 3) : readAt combined j = coeff ((first ∘ second) j) := by
  unfold readAt combined point
  rw [Category.assoc, select_coord, lift_coord]
  rfl

private theorem control_read (j : Fin 3) : readAt control j = coeff (first (other j)) := by
  unfold readAt control point
  rw [Category.assoc, Category.assoc, select_coord, select_coord, lift_coord]
  rfl

example : (readAt successive 0, readAt successive 1, readAt successive 2) = (3, 9, 3) := by
  simp only [successive_read]
  decide

example : (readAt combined 0, readAt combined 1, readAt combined 2) = (3, 9, 3) := by
  simp only [combined_read]
  decide

example : readAt successive 0 * readAt successive 2 = 9 ∧
    readAt combined 0 * readAt combined 2 = 9 ∧ readAt control 0 * readAt control 2 = 0 := by
  simp only [successive_read, combined_read, control_read]
  decide

example : (∏ j, successive ≫ coord R 2 3 ((![0, 2, 0] : Fin 3 → Fin 3) j)) = 0 :=
  prod_coord R 2 3 successive ![0, 2, 0]

example : successive = combined := congrArg (point ≫ ·) (select_comp R 2 first second)

end HigherTupleSelectionCompositionTest
