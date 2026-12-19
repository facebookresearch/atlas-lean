/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SingleItemMisreport
import MathlibExt.GameTheory.MechanismDesign.VickreyWinner
import Mathlib.Tactic

/-! # Price ranks and endpoint ties

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercises 14.1–14.2, p. 264 (truthfulness questions). The numerical endpoint, interior loss, repeated top bid and zero-value checks below are proved here. -/

open MathlibExt.GameTheory.SingleItemMisreport
open scoped NNReal

-- At the very same rival bid, changing the tie rule exchanges attainment and zero loss.
example : secondUtility (fun _ => true) 7 7 2 - secondUtility (fun _ => true) 7 2 2 = 0 ∧
    secondUtility (fun _ => false) 7 7 2 - secondUtility (fun _ => false) 7 2 2 = 5 ∧
    secondUtility (fun _ => false) 2 2 7 - secondUtility (fun _ => false) 2 7 7 = 0 ∧
    secondUtility (fun _ => true) 2 2 7 - secondUtility (fun _ => true) 2 7 7 = 5 := by
  norm_num [secondUtility]

-- At a rival price equal to value the payoff vanishes even if allocation changes. A strictly
-- intermediate rival gives a strict loss, including a zero-valued bidder reporting positively.
example (tie : ℝ≥0 → Bool) : secondUtility tie 0 7 0 = 0 ∧
    secondUtility tie 0 0 3 - secondUtility tie 0 7 3 = 3 ∧
    secondUtility tie 7 7 5 - secondUtility tie 7 2 5 = 2 := by
  norm_num [secondUtility]

-- An unattained least upper bound: bidder zero wins ties and underbids at one.
example : IsLUB (Set.range (fun q => secondUtility (fun _ => true) 3 3 q -
    secondUtility (fun _ => true) 3 1 q)) 2 ∧
    ∀ q, secondUtility (fun _ => true) 3 3 q - secondUtility (fun _ => true) 3 1 q ≠ 2 := by
  have h := sharp_loss (fun _ => true) 3 1
  constructor
  · convert h.1 using 1; norm_num
  · intro q; have hh := h.2.1 (by norm_num) q; norm_num at hh; exact hh

-- With repeated high bids the third price is still the minimum, not the best losing bid.
-- Use the actual least-index winner, keeping the other two bids fixed in the deviation.
private noncomputable def choose (a : Fin 3 → ℝ≥0) := vickreyWinner (fun j => (a j : ℝ))
private lemma legal (a : Fin 3 → ℝ≥0) (j : Fin 3) : a j ≤ a (choose a) :=
  vickreyWinner_max (fun j => (a j : ℝ)) j

example : let a : Fin 3 → ℝ≥0 := ![2, 4, 1]
    thirdUtility choose 0 2 (Function.update a 0 4) - thirdUtility choose 0 2 a = 1 := by
  let a : Fin 3 → ℝ≥0 := ![2, 4, 1]
  let dev := Function.update a 0 4
  have lost : choose a ≠ 0 := by
    intro h; have m := legal a 1; rw [h] at m; norm_num [a] at m
  have win : choose dev = 0 := by
    refine (MathlibExt.GameTheory.MechanismDesign.vickreyWinner_eq_iff _ 0).mpr
      ⟨fun j => ?_, fun j hj => absurd hj (Fin.not_lt_zero _)⟩
    fin_cases j <;> norm_num [dev, a]
  change thirdUtility choose 0 2 dev - thirdUtility choose 0 2 a = 1
  norm_num [thirdUtility, lost, win, dev, a]
