/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConditionalCspRounding
import Mathlib.Tactic

open MathlibExt.Complexity Finset Function
open scoped BigOperators

-- Three Boolean variables. Variable 0 is `true` with probability 1/3; the others are fair.
private def p : Fin 3 → Bool → ℚ :=
  fun i b => if i = 0 then (if b then 1 / 3 else 2 / 3) else 1 / 2

-- One constraint of weight one on the scope {0, 2}: score one when both labels are `true`.
private def hc : Unit → (Fin 3 → Bool) → ℚ := fun _ y => if y 0 = true ∧ y 2 = true then 1 else 0

private def J : Unit → Finset (Fin 3) := fun _ => {0, 2}

private lemma p_nn (i : Fin 3) (b : Bool) : 0 ≤ p i b := by
  unfold p; split_ifs <;> norm_num

private lemma p_mass (i : Fin 3) : ∑ b, p i b = 1 := by
  unfold p; split_ifs <;> norm_num [Fintype.sum_bool]

private lemma dep (c : Unit) : DependsOn (hc c) (↑(J c) : Set (Fin 3)) := by
  intro u v same
  simp only [hc, same 0 (by simp [J]), same 2 (by simp [J])]

-- The starting assignment: every label is `true`, in particular label 2.
private def x0 : Fin 3 → Bool := fun _ => true

-- Rounding variables 0 and 1 in order: the remaining value and its local form (an average
-- over variable 0 only) are 1/3, and the rounded assignment keeps label 2, sets label 0 to
-- `true` and has score one.
example : ([0, 1] : List (Fin 3)).foldr (fun i g y => ∑ a, p i a * g (update y i a))
      (fun y => ∑ c : Unit, 1 * hc c y) x0 = 1 / 3 ∧
    (∑ c : Unit, 1 * (([0, 1] : List (Fin 3)).filter (fun i => decide (i ∈ J c))).foldr
      (fun i g y => ∑ a, p i a * g (update y i a)) (hc c) x0) = 1 / 3 ∧
    ∃ y : Fin 3 → Bool, y 2 = true ∧ y 0 = true ∧ (∑ c : Unit, 1 * hc c y) = 1 := by
  obtain ⟨loc, y, -, same, opt⟩ := conditional_csp_rounding p p_nn p_mass (fun _ => 1) J hc dep
    [0, 1] x0
  have e : (([0, 1] : List (Fin 3)).filter (fun i => decide (i ∈ J ()))) = [0] := by decide
  have local3 : (∑ c : Unit, 1 * (([0, 1] : List (Fin 3)).filter
      (fun i => decide (i ∈ J c))).foldr (fun i g y => ∑ a, p i a * g (update y i a)) (hc c) x0) =
      1 / 3 := by
    simp [e, p, hc, x0]
  have y2 : y 2 = true := same 2 (by decide)
  -- Fixing variable 0 with the later variable 1 still free: `true` is a best label.
  have best := opt [] 0 [1] rfl true
  simp only [List.foldr_cons, List.foldr_nil, one_mul] at best
  have y0 : y 0 = true := by
    by_contra hy
    norm_num [p, hc, y2, hy, update] at best
  exact ⟨loc.trans local3, local3, y, y2, y0, by simp [hc, y0, y2]⟩
