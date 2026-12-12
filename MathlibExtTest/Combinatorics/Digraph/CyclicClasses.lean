/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.CyclicClassesMatrix

open Digraph.CyclicClasses Quiver.CyclicClasses

-- A two-class digraph with class sizes one and two, not a directed cycle. Cycles through
-- either leaf return in two steps. With root at a leaf, the two classes rotate.
private abbrev star : Digraph (Fin 3) := Digraph.mk' fun u v => decide
  ((u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0))

private theorem connected_star : @Quiver.IsStronglyConnected _ (arrows star) :=
  (strongCheck_spec star).mp (by decide +kernel)

example : computePeriod star 0 = 2 ∧ computePeriod star 1 = 2 ∧
    List.map (classIndex star 0) [0, 1, 2] = [0, 1, 1] ∧
    List.map (classIndex star 1) [0, 1, 2] = [1, 0, 0] := by decide +kernel

example : reaches star 5 1 2 = false ∧ reaches star 6 1 2 = true ∧
    reaches star 5 0 2 = true ∧ reaches star 6 0 2 = false := by decide +kernel

example : @period _ (arrows star) (0 : Fin 3) = 2 := by
  rw [← computePeriod_spec star connected_star]; decide +kernel

-- A strongly connected graph with return lengths two and three. Period one guarantees an
-- eventual full table, not an immediate one: at the root there is no walk of length one.
private abbrev mixing : Digraph (Fin 3) := Digraph.mk' fun u v => decide
  ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0))

example : strongCheck mixing = true ∧ computePeriod mixing 0 = 1 ∧
    reaches mixing 1 0 0 = false ∧ reaches mixing 2 0 0 = true ∧ reaches mixing 3 0 0 = true ∧
    ∀ x y, reaches mixing 5 x y = true := by decide +kernel

example : ∃ B, ∀ n ≥ B, ∀ x y : Fin 3, n ∈ @Quiver.CyclicClasses.spectrum _ (arrows mixing) x y := by
  let h := (strongCheck_spec mixing).mp (by decide +kernel)
  apply (@primitive_iff _ (arrows mixing) _ h 0).mp
  rw [← computePeriod_spec mixing h]; decide +kernel

-- Positive return is separate from strong connectivity. A loopless singleton has only the
-- empty walk and period zero, whereas adding a loop makes every length attainable.
example : strongCheck (⊥ : Digraph (Fin 1)) = true ∧ computePeriod (⊥ : Digraph (Fin 1)) 0 = 0 ∧
    reaches (⊥ : Digraph (Fin 1)) 0 0 0 = true ∧ reaches (⊥ : Digraph (Fin 1)) 1 0 0 = false ∧
    computePeriod (⊤ : Digraph (Fin 1)) 0 = 1 ∧ reaches (⊤ : Digraph (Fin 1)) 4 0 0 = true := by
  decide +kernel

-- The same roots and periods can be used with the matrix-based digraph interface.
example : star.HasPeriod 2 ∧ ¬star.HasPeriod 1 := by
  simp only [hasPeriod_iff_computePeriod star connected_star (0 : Fin 3)]
  decide +kernel

example : 0 < (star.adjMatrix ℕ ^ 6) 1 2 ∧ ¬0 < (star.adjMatrix ℕ ^ 5) 1 2 := by
  simp only [adjMatrix_pow_pos_iff, ← reaches_iff]
  decide +kernel

example : (⊥ : Digraph (Fin 1)).HasPeriod 0 := by
  apply (hasPeriod_iff_computePeriod _ ((strongCheck_spec _).mp (by decide +kernel)) 0 0).mpr
  decide +kernel

-- The root reaches both vertices, but cannot return to itself in positive time. The loop
-- at the other vertex forces discrepancy one, so strong connectivity cannot be omitted.
private abbrev outward : Digraph (Fin 2) := Digraph.mk' fun _ v => decide (v = 1)
example : strongCheck outward = false ∧ computePeriod outward 0 = 1 ∧
    @period _ (arrows outward) (0 : Fin 2) = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  let _ : Quiver.{0} (Fin 2) := arrows outward
  apply Nat.eq_zero_of_not_pos; rw [period_pos_iff]
  rintro ⟨p, hp⟩; cases p with
  | nil => simp at hp
  | cons q e => exact (by decide : (0 : Fin 2) ≠ 1) (of_decide_eq_true e.down)
