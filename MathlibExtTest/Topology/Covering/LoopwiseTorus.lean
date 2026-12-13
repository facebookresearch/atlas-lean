/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.LoopwiseTorus
import Mathlib.Tactic

noncomputable section

open Set Function LoopwiseCover

namespace LoopwiseTorusTest

-- These are different walks, not merely abstract elements of the parity group.
private def walk (i j : ℤ) := (AddCircle.zsmulLoop 1 0 i).prod (AddCircle.zsmulLoop 1 0 j)

private abbrev closed (p : ThreeTori → UnitAddCircle × UnitAddCircle) (i j : ℤ) :=
  {f : C(unitInterval, ThreeTori) // p ∘ f = walk i j ∧ f 1 = f 0}

example : Nat.card (closed left (-3) 2) = 2 ∧ Nat.card (closed right (-3) 2) = 2 := by
  have h := closed_counts (walk (-3) 2)
  rw [show wind (walk (-3) 2) = (1, 0) from (wind_axes ..).trans (by decide)] at h
  exact h

example : Nat.card (closed left 4 (-2)) = 6 ∧ Nat.card (closed right 4 (-2)) = 6 := by
  have h := closed_counts (walk 4 (-2))
  rw [show wind (walk 4 (-2)) = 0 from (wind_axes ..).trans (by decide)] at h
  exact h

-- Two odd windings cancel on the diagonal double, but switch the first-coordinate double.
example (z : UnitAddCircle × UnitAddCircle) (p : Path (doubleBoth z) (doubleBoth z))
    (h : wind p = (1, 1)) (k : ZMod 2) :
    right_cov.monodromy (.mk p) (rightLabels z (2, k)) = rightLabels z (2, k) ∧
    right_cov.monodromy (.mk p) (rightLabels z (0, k)) ≠ rightLabels z (0, k) := by
  rw [(transport z p).2, (transport z p).2, h, (rightLabels z).injective.eq_iff,
    (rightLabels z).injective.ne_iff]
  rw [rperm_apply, rperm_apply]; decide +revert

-- No single sheet on the right can correspond to the left singleton for both coordinate loops.
example : ¬ ∃ e : LeftSheet ≃ RightSheet, ∀ a,
    e (lperm (1, 0) a) = rperm (1, 0) (e a) ∧ e (lperm (0, 1) a) = rperm (0, 1) (e a) := by
  rintro ⟨e, he⟩; obtain ⟨h₁, h₂⟩ := he (.inr false)
  rw [lperm_singleton] at h₁ h₂
  generalize e (.inr false) = j at h₁ h₂
  obtain ⟨i, k⟩ := j; rw [rperm_apply] at h₁ h₂
  have never : ∀ (i : Fin 3) (k : ZMod 2),
      ¬ (k = (if i = 0 then 1 else if i = 1 then 0 else 1 + 0) + k ∧
         k = (if i = 0 then 0 else if i = 1 then 1 else 0 + 1) + k) := by decide
  exact never i k ⟨congrArg Prod.snd h₁, congrArg Prod.snd h₂⟩

open KleinOrbit

-- Two copies of the six-sheet ambiguity persist after adding the same singleton to each side.
private def lhs : Kind → ℕ | .regular => 2 | .point => 5 | _ => 0
private def rhs : Kind → ℕ | .regular => 0 | .point => 1 | _ => 2

example : lhs ≠ rhs ∧ (∀ v, marks lhs v = marks rhs v) ∧ marks lhs 0 = 13 := by
  refine ⟨fun h ↦ (by decide : (2 : ℕ) ≠ 0) (congrFun h .regular), (marks_iff lhs rhs).mpr ?_, ?_⟩
  · exact ⟨2, by decide⟩
  · decide

end LoopwiseTorusTest
