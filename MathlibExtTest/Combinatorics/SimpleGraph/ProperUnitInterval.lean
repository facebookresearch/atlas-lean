/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ProperUnitInterval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace ProperUnitIntervalTest
open SimpleGraph SimpleGraph.ProperUnitInterval Finset

-- Two true twins (1,2), two nontrivial overlapping cliques, and an isolated vertex.
private def r : Fin 6 → Fin 6 := ![2, 3, 3, 4, 4, 5]
private abbrev g := fromBoundary r
private instance : DecidableRel g.Adj := fun i j => inferInstanceAs
  (Decidable (i < j ∧ j ≤ r i ∨ j < i ∧ i ≤ r j))
private abbrev id6 := Equiv.refl (Fin 6)
example : Umbrella g id6 := umbrella_fromBoundary (by decide +kernel : Monotone r)
example : violations g id6 = ∅ := by decide +kernel
example : List.ofFn (coordinate g id6) = [1, 3/2, 7/4, 9/4, 3, 5] := by decide +kernel
example : StrictUnit g (coordinate g id6) := strict_coordinate (empty_iff.mp (by decide +kernel))
example : List.ofFn (boundary g id6) = [2, 3, 3, 4, 4, 5] := by decide +kernel
example : ∀ i : Fin 6, (i = 1 ∨ g.Adj 1 i) ↔ (i = 2 ∨ g.Adj 2 i) := by decide +kernel
example : boundary g id6 4 = 4 ∧ coordinate g id6 4 + 1 < coordinate g id6 5 := by decide +kernel

-- Swapping the middle and last vertices of a path makes its first order invalid,
-- not the graph: exactly the two directions along the path are accepted.
private def path : SimpleGraph (Fin 3) := fromBoundary ![1, 2, 2]
private instance : DecidableRel path.Adj := fun i j => inferInstanceAs
  (Decidable (i < j ∧ j ≤ (![1, 2, 2] : Fin 3 → Fin 3) i ∨
    j < i ∧ i ≤ (![1, 2, 2] : Fin 3 → Fin 3) j))
example : violations path (Equiv.swap 1 2) = {(0, 1, 2)} := by decide +kernel
example : (realize? path (Equiv.swap 1 2)).isNone := by decide +kernel
example : (orders path (Equiv.refl _)).card = 2 := by decide +kernel

-- An ordinary interval model of the claw: the center contains three distinct points.
-- No ordering of its four labels yields a unit representation.
private abbrev claw := starGraph (0 : Fin 4)
private instance : DecidableRel claw.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (x = 0 ∨ y = 0)))
private def leftEnd (i : Fin 4) : ℝ := i.val
private def rightEnd (i : Fin 4) : ℝ := if i = 0 then 4 else i.val
private noncomputable def ordinaryClaw : Model claw where
  left := leftEnd
  right := rightEnd
  ordered := by intro i; fin_cases i <;> norm_num [leftEnd, rightEnd, Fin.isValue]
  edge := by
    intro u v ne; rw [starGraph_adj, Set.Icc_inter_Icc, Set.nonempty_Icc]
    fin_cases u <;> fin_cases v <;> norm_num [leftEnd, rightEnd, Fin.isValue] at *
example : Nonempty (Model claw) := ⟨ordinaryClaw⟩
example : orders claw (Equiv.refl _) = ∅ := by decide +kernel
example : ¬claw.IsClawFree := by
  unfold SimpleGraph.IsClawFree; decide +kernel
example : ¬IsProper claw := by
  intro h; have yes := (orders_nonempty_iff claw (Equiv.refl _)).mpr ((roberts claw).mp h)
  rw [show orders claw (Equiv.refl _) = ∅ by decide +kernel] at yes; exact not_nonempty_empty yes
-- The same class theorem works from a genuinely nonproper ordinary model:
-- a three-vertex path whose middle interval strictly contains both end intervals.
private def pathL (i : Fin 3) : ℝ := if i = 1 then 0 else i.val + 1
private def pathR (i : Fin 3) : ℝ := if i = 1 then 4 else i.val + 1
private noncomputable def nestedPath : Model path where
  left := pathL
  right := pathR
  ordered := by intro i; fin_cases i <;> norm_num [pathL, pathR, Fin.isValue]
  edge := by
    intro u v ne; rw [Set.Icc_inter_Icc, Set.nonempty_Icc]
    change (_ ∧ _ ∨ _ ∧ _) ↔ _
    fin_cases u <;> fin_cases v <;> norm_num [pathL, pathR, Fin.isValue] at *
example : IsUnit path := (unit_iff_interval_clawFree path).mpr
  ⟨⟨nestedPath⟩, by unfold SimpleGraph.IsClawFree; decide +kernel⟩
example : IsUnit (⊥ : SimpleGraph (Fin 0)) :=
  (unit_iff_orderable _).mpr ⟨0, Equiv.refl _, fun i => i.elim0⟩

end ProperUnitIntervalTest
