/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.GeneralAuction
import Mathlib.Tactic.NormNum

/-! Clients for the general-law single-agent bound: an atom with buying at equality. -/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

/-- Posting price `1`, buying at equality. -/
private noncomputable def atOne (t : ℝ) : ℝ := if 1 ≤ t then 1 else 0

private theorem isIncentiveCompatibleOn_atOne (b : ℝ) :
    IsIncentiveCompatibleOn atOne atOne 0 b := by
  intro s _ t _
  unfold truthfulUtility atOne
  split_ifs <;> linarith

-- A point mass at `1` (an atom, not a density): the price `1` sells with probability one and the
-- bound `∫ P ≤ R (∫ Q)` holds with the curve `R q = q`, here with equality `1 ≤ 1`.
example : ∫ t, atOne t ∂(Measure.dirac (1 : ℝ)) ≤ (fun q : ℝ => q)
    (∫ t, atOne t ∂(Measure.dirac (1 : ℝ))) :=
  integral_payment_le_of_concave_general (by simp) isIncentiveCompatibleOn_atOne
    (fun t _ => by unfold atOne; split_ifs <;> norm_num)
    (by norm_num [truthfulUtility, atOne]) (integrable_dirac ENNReal.coe_lt_top)
    (concaveOn_id (convex_Icc 0 1)) fun c _ q hq hcq => by
      rcases eq_or_lt_of_le hq.1 with h | h
      · rw [← h]; simp
      · -- the atom accepts `c` only if `c ≤ 1`
        have hc : c ≤ 1 := by
          by_contra hc
          push Not at hc
          have : (Measure.dirac (1 : ℝ)).real (Ici c) = 0 := by
            simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
              Set.indicator, not_le.2 hc]
          linarith
        show c * q ≤ q
        nlinarith [hq.1]

example : ∫ t, atOne t ∂(Measure.dirac (1 : ℝ)) = 1 := by
  simp [atOne]
