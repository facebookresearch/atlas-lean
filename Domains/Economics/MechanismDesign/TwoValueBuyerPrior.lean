/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MechanismDesign.TwoValueBuyer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The buyer with value 1 or 3 under every prior

The buyer has value `1` with probability `1 - p` and value `3` with probability `p`, for
`0 ≤ p ≤ 1`; the proofs only use `0 ≤ p`. Every individually rational, incentive-compatible
menu with probabilities in `[0, 1]` and arbitrary real charges earns at most `max 1 (3 p)`.
The posted price `1` attains the bound when `p ≤ 1 / 3` and the posted price `3` when
`p ≥ 1 / 3`; at `p = 1 / 3` both do.

## Main results

* `TwoValueBuyer.revenueAt_le_max`: the bound `max 1 (3 p)` over all menus.
* `TwoValueBuyer.thresholdMenu_optimal`: the threshold posted price attains it.
-/

@[expose] public section

namespace MathlibExt.Economics.TwoValueBuyer

open MathlibExt.Economics.Screening

/-- The low participation and high incentive constraints bound the expected charge by
`(1 - 3 p) q_L + 3 p q_H`. -/
theorem revenueAt_le_linear (p : ℝ) (hp0 : 0 ≤ p) (m : Menu)
    (hir : IndividuallyRational 1 3 m) (hic : IncentiveCompatible 1 3 m) :
    revenueAt (1 - p) p m ≤ (1 - 3 * p) * m.qL + 3 * p * m.qH := by
  have h1 := hir.1
  have h2 := hic.1
  simp only [utility] at h1 h2
  have h3 : p * m.tH ≤ p * (3 * m.qH - 3 * m.qL + m.tL) :=
    mul_le_mul_of_nonneg_left (by linarith) hp0
  simp only [revenueAt]
  nlinarith

/-- **Bound under every prior.** For every `p ≥ 0`, in particular every prior `(1 - p, p)`,
every individually rational, incentive-compatible menu with probabilities in `[0, 1]` and
arbitrary real charges earns at most `max 1 (3 p)`. -/
theorem revenueAt_le_max (p : ℝ) (hp0 : 0 ≤ p) (m : Menu) (hm : ProbabilityMenu m)
    (hir : IndividuallyRational 1 3 m) (hic : IncentiveCompatible 1 3 m) :
    revenueAt (1 - p) p m ≤ max 1 (3 * p) := by
  have h := revenueAt_le_linear p hp0 m hir hic
  obtain ⟨hqL0, hqL1, -, hqH1⟩ := hm
  have hH : 3 * p * m.qH ≤ 3 * p := by nlinarith
  rcases le_total p (1 / 3) with hp | hp
  · have hL : (1 - 3 * p) * m.qL ≤ 1 - 3 * p :=
      mul_le_of_le_one_right (by linarith) hqL1
    exact (by linarith : revenueAt (1 - p) p m ≤ 1).trans (le_max_left _ _)
  · have hL : (1 - 3 * p) * m.qL ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hqL0
    exact (by linarith : revenueAt (1 - p) p m ≤ 3 * p).trans (le_max_right _ _)

/-- The posted price `1` below the threshold `1 / 3`, the posted price `3` above it. -/
noncomputable def thresholdMenu (p : ℝ) : Menu :=
  if p ≤ 1 / 3 then postedOne else postedThree

/-- **Threshold optimality.** For every `p ≥ 0`, in particular every prior, the threshold
posted price has probabilities in `[0, 1]`, is individually rational and incentive compatible,
earns `max 1 (3 p)`, and no individually rational, incentive-compatible menu with probabilities
in `[0, 1]` earns more. -/
theorem thresholdMenu_optimal (p : ℝ) (hp0 : 0 ≤ p) :
    ProbabilityMenu (thresholdMenu p) ∧ IndividuallyRational 1 3 (thresholdMenu p) ∧
      IncentiveCompatible 1 3 (thresholdMenu p) ∧
      revenueAt (1 - p) p (thresholdMenu p) = max 1 (3 * p) ∧
      ∀ m : Menu, ProbabilityMenu m → IndividuallyRational 1 3 m → IncentiveCompatible 1 3 m →
        revenueAt (1 - p) p m ≤ revenueAt (1 - p) p (thresholdMenu p) := by
  have hval : revenueAt (1 - p) p (thresholdMenu p) = max 1 (3 * p) := by
    unfold thresholdMenu
    split_ifs with hp
    · simp only [revenueAt, postedOne]
      rw [max_eq_left (by linarith)]
      ring
    · simp only [revenueAt, postedThree]
      rw [max_eq_right (by linarith)]
      ring
  refine ⟨?_, ?_, ?_, hval, fun m hm hir hic => hval ▸ revenueAt_le_max p hp0 m hm hir hic⟩
  · unfold thresholdMenu
    split_ifs
    · simp only [ProbabilityMenu, postedOne]
      norm_num
    · exact postedThree_probabilityMenu
  · unfold thresholdMenu
    split_ifs
    · exact postedOne_individuallyRational_incentiveCompatible.1
    · exact postedThree_individuallyRational
  · unfold thresholdMenu
    split_ifs
    · exact postedOne_individuallyRational_incentiveCompatible.2
    · exact postedThree_incentiveCompatible

end MathlibExt.Economics.TwoValueBuyer
