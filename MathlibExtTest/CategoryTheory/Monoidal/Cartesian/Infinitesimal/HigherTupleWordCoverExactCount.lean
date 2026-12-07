/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWordCoverExactCount
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.RingTheory.DualNumber

/-!
# Tight and overlapping covers of two-label supports

The three edges of a triangle cover each two-label support exactly once, even when each
selector repeats its first label. Duplicating an edge keeps word coverage but introduces
a second containing block for that edge. The native restrictions retain the repeated entry.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj DualNumber

namespace HigherTupleWordCoverExactCountTest

private def edges (i j : Fin 3) : Fin 3 := i.succAbove (if j = 1 then 1 else 0)
private def overlap (i : Fin 4) (j : Fin 3) : Fin 3 :=
  edges (if h : i.val < 3 then ⟨i.val, h⟩ else 2) j

private theorem coversEdges : CoversWords 1 edges := by
  show ∀ w : Fin 2 → Fin 3, ∃ i, ∃ v : Fin 2 → Fin 3, ∀ t, edges i (v t) = w t
  decide

private theorem coversOverlap : CoversWords 1 overlap := by
  show ∀ w : Fin 2 → Fin 3, ∃ i, ∃ v : Fin 2 → Fin 3, ∀ t, overlap i (v t) = w t
  decide

private theorem edgeSize : ∀ i, (Finset.univ.image (edges i)).card = 2 := by decide
private theorem overlapSize : ∀ i, (Finset.univ.image (overlap i)).card = 2 := by decide

example : CoversWords 1 edges ∧ (∀ i, (Finset.univ.image (edges i)).card = 2) ∧
    Nat.choose 3 2 = Fintype.card (Fin 3) * Nat.choose 2 2 :=
  ⟨coversEdges, edgeSize, by decide⟩

example : CoversWords 1 overlap ∧ (∀ i, (Finset.univ.image (overlap i)).card = 2) ∧
    Nat.choose 3 2 < Fintype.card (Fin 4) * Nat.choose 2 2 :=
  ⟨coversOverlap, overlapSize, by decide⟩

example : ∀ s : Finset (Fin 3), s.card = 2 →
    ∃ i : Fin 3, s ⊆ Finset.univ.image (edges i) ∧
      ∀ j : Fin 3, s ⊆ Finset.univ.image (edges j) → j = i := by decide

private def edge01 : Finset (Fin 3) := {0, 1}

example : edge01.card = 2 ∧
    (∀ i : Fin 3, edge01 ⊆ Finset.univ.image (edges i) ↔ i = 2) := by decide

example : edge01 ⊆ Finset.univ.image (overlap 2) ∧
    edge01 ⊆ Finset.univ.image (overlap 3) ∧ (2 : Fin 4) ≠ 3 := by decide

example : edges 2 0 = 0 ∧ edges 2 2 = 0 ∧ edges 2 1 = 1 := by decide

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := DualNumber ℤ
private abbrev T := 𝟙_ Type
private def weight (j : Fin 3) : ℤ := ![2, 3, 5] j
private def entry (j : Fin 3) : T ⟶ R := ↾fun _ ↦ TrivSqZeroExt.inr (weight j)

private def point : T ⟶ higherInfinitesimalsTuple R 1 3 :=
  lift R 1 3 entry (fun w ↦ by
    rw [Fin.prod_univ_two]
    apply ConcreteCategory.ext_apply
    intro _
    exact TrivSqZeroExt.inr_mul_inr ℤ _ _)

private def read (f : Fin 3 → Fin 3) (j : Fin 3) : ℤ :=
  ((point ≫ select R 1 f ≫ coord R 1 3 j) PUnit.unit).snd

private theorem read_eval (f : Fin 3 → Fin 3) (j : Fin 3) : read f j = weight (f j) := by
  unfold read point select
  rw [lift_coord, lift_coord]
  rfl

example : (read (edges 2) 0, read (edges 2) 1, read (edges 2) 2) = (2, 3, 2) := by
  simp only [read_eval]
  decide

example : (read (overlap 3) 0, read (overlap 3) 1, read (overlap 3) 2) = (2, 3, 2) := by
  simp only [read_eval]
  decide

example : ∀ s : Finset (Fin 2), s.card ≠ 3 := fun s hs ↦
  (by decide : ¬ (3 : ℕ) ≤ 2) (hs ▸ Finset.card_le_univ s)

end HigherTupleWordCoverExactCountTest
