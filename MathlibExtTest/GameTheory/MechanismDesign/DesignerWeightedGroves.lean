/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.DesignerWeightedGroves
import Mathlib.Tactic

/-! # Concrete designer offsets and deviations

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercises 16.1 and 16.3, p. 297 (designer surplus and weighted choice). The binary project, its pivot payments, and the distinct-outcome tie and weighted loss checks below are proved here. -/

open MathlibExt.GameTheory.MechanismDesign.AffineMaximizer
open MathlibExt.GameTheory.MechanismDesign.VCG Finset Function

private abbrev Project := (Set.univ : Set Bool)
private def yes : Project := ⟨true, Set.mem_univ _⟩
private def no : Project := ⟨false, Set.mem_univ _⟩
private def designer (a : Project) : ℝ := if a.val then -4 else 0
private def values (x : ℝ) (i a : Bool) : ℝ := if a then (if i then 2 else x) else 0
private noncomputable def rule (v : Bool → Bool → ℝ) : Project :=
  if designer no + welfare v no ≤ designer yes + welfare v yes then yes else no

private lemma best (v : Bool → Bool → ℝ) (a : Project) :
    designer a + welfare v a ≤ designer (rule v) + welfare v (rule v) := by
  rcases a with ⟨a, ha⟩; cases a
  · change designer no + welfare v no ≤ _
    unfold rule; split_ifs with h <;> first | exact h | exact le_rfl
  · change designer yes + welfare v yes ≤ _
    unfold rule; split_ifs with h <;> first | exact le_rfl | exact le_of_not_ge h

private lemma pivot_value (x : ℝ) (i : Bool) : designerPivot designer i (values x) =
    max (designer no + othersWelfare (values x) i no)
      (designer yes + othersWelfare (values x) i yes) := by
  apply le_antisymm
  · apply sup'_le; intro a _; rcases a with ⟨a, _⟩; cases a
    · exact le_max_left ..
    · exact le_max_right ..
  · apply max_le
    · exact le_sup' (fun a : Project => designer a + othersWelfare (values x) i a) (mem_univ no)
    · exact le_sup' (fun a : Project => designer a + othersWelfare (values x) i a) (mem_univ yes)

private noncomputable def charge := weightedGrovesPayment (fun _ : Bool => 1) designer
  (designerPivot designer) rule

private lemma without (v : Bool → Bool → ℝ) (i a : Bool) : othersWelfare v i a = v (!i) a := by
  unfold othersWelfare; cases i
  · rw [show (univ : Finset Bool).erase false = {true} by decide]; simp
  · rw [show (univ : Finset Bool).erase true = {false} by decide]; simp

-- With values (3,2) the project creates surplus 1. Without either bidder it would not be
-- built. The bidder charges are 2 and 1, not the designer's gross cost 4 or the bid sum 5.
example : rule (values 3) = yes ∧ charge (values 3) false = 2 ∧ charge (values 3) true = 1 ∧
    IsIncentiveCompatible (fun v => (rule v : Bool)) charge := by
  have spec := designer_pivot_spec designer rule best
  have p := (spec.2 (values 3)).1
  have chosen : rule (values 3) = yes := by norm_num [rule, designer, no, yes, welfare, values]
  refine ⟨chosen, ?_, ?_, spec.1⟩ <;> unfold charge <;> rw [(p _).1, chosen, pivot_value] <;>
    norm_num [without, designer, values, no, yes]

-- At values (2,2), choosing the project ties the outside option in true surplus. Reporting
-- zero instead changes the outcome, yet the first bidder gains nothing and loses nothing.
example : let v := values 2
    let d := update v false (fun _ => 0)
    rule v = yes ∧ rule d = no ∧
      v false (rule d) - charge d false = v false (rule v) - charge v false := by
  let v := values 2
  let d := update v false (fun _ => 0)
  have diff : d = values 0 := by funext i a; cases i <;> cases a <;> simp [d, v, values]
  have truth : rule v = yes := by norm_num [rule, v, designer, no, yes, welfare, values]
  have dev : rule (values 0) = no := by norm_num [rule, designer, no, yes, welfare, values]
  have spec := designer_pivot_spec designer rule best
  change rule v = yes ∧ rule d = no ∧ _
  refine ⟨truth, diff ▸ dev, ?_⟩
  change v false (rule d) - charge d false = v false (rule v) - charge v false
  rw [diff]; unfold charge; rw [((spec.2 _).1 _).1, ((spec.2 _).1 _).1, dev, truth]
  norm_num [v, pivot_value, without, designer, values, no, yes]

-- An own-report-independent term can be arbitrary. At unequal positive weights the loss
-- is scaled by the payer's weight, not the other bidder's weight or their sum.
example (v : Bool → Bool → ℝ) (r : Bool → ℝ) (f : (Bool → Bool → ℝ) → Project) :
    let w := fun i : Bool => if i then (3 : ℝ) else 2
    let p := weightedGrovesPayment w designer (fun _ _ => 7) f
    let d := update v true r
    3 * ((v true (f v) - p v true) - (v true (f d) - p d true)) =
      affineScore w designer v (f v) - affineScore w designer v (f d) :=
  (deviation_score_gap (fun i : Bool => if i then 3 else 2) designer (fun _ _ => 7) f
    (fun _ _ _ => rfl) true (by norm_num) v r).1
