/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiLawLower
import Mathlib.Tactic.NormNum

/-! Clients for the sharp ex ante bound on actual laws. -/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
  (TriParam triLaw acceptProb_triLaw revenueCurve IsRegular isRegular_triLaw triLaw_Iio_zero
    anonymousReceipt revenueCurve_triLaw)
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

-- `ρ` is the least upper bound over actual independent regular laws.
example : IsLUB normalizedExAnteRevenues alaeiRho := isLUB_normalizedExAnteRevenue

-- The lower witness supplies ρ − ε ≤ e; the other inequality comes from the separate
-- upper-bound part of the least upper bound, not from an assertion of finite attainment.
example {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ normalizedExAnteRevenues, alaeiRho - ε ≤ e ∧ e ≤ alaeiRho := by
  obtain ⟨e, he, hlo⟩ := exists_laws_ge hε
  exact ⟨e, he, hlo, isLUB_normalizedExAnteRevenue.1 he⟩

-- Actual laws beat `2.38`: some normalized family of triangular laws has ex ante revenue above
-- `2.38`, so no constant `≤ 2.38` bounds `EAR / AP` over regular laws.
example : ∃ e ∈ normalizedExAnteRevenues, (238 : ℝ) / 100 < e := by
  have hρ : (238 : ℝ) / 100 < alaeiRho :=
    lowerBound_four_of_isTriangularAPBound isTriangularAPBound_alaeiRho
  obtain ⟨e, he, hge⟩ := exists_laws_ge (ε := (alaeiRho - 238 / 100) / 2) (by linarith)
  exact ⟨e, he, by linarith⟩

example : ¬ ∀ e ∈ normalizedExAnteRevenues, e ≤ 2 := by
  intro h
  have := isLUB_normalizedExAnteRevenue.2 h
  linarith [lowerBound_four_of_isTriangularAPBound isTriangularAPBound_alaeiRho]

/-- One triangular bidder `TRI(1, r = 1)`: value `1` with an atom `1/2`. -/
private def θ₁ : TriParam := ⟨1, 1, one_pos, one_pos⟩

-- Its raw revenue curve at `1/2` is `1/2` (the triangle's apex), with inclusive sale at the atom.
example : revenueCurve (triLaw θ₁) (1 / 2) = 1 / 2 := by
  rw [revenueCurve_triLaw θ₁ (by norm_num) (by norm_num)]
  norm_num [θ₁]

-- Its actual anonymous-pricing revenue at any price is at most `1/2`, so `EAR ≤ ρ / 2`.
example : exAnteRevenue (fun _ : Fin 1 => revenueCurve (triLaw θ₁)) ≤ alaeiRho * (1 / 2) := by
  refine exAnteRevenue_revenueCurve_le_alaeiRho_mul (fun _ : Fin 1 => triLaw θ₁)
    (fun _ => triLaw_Iio_zero _) (fun _ => isRegular_triLaw _) fun p hp => ?_
  rw [expectedAnonymousRevenue_eq_priceRev]
  simp only [priceRev, Finset.univ_unique, Finset.prod_singleton, acceptProb_triLaw]
  simp only [θ₁, max_eq_left hp.le]
  split_ifs with h
  · norm_num
  · -- `p · 1/(p + 1) ≤ 1/2` for `0 < p ≤ 1`
    push Not at h
    rw [show 1 - (1 - 1 / (p + 1)) = 1 / (p + 1) by ring, mul_one_div,
      div_le_iff₀ (by linarith)]
    linarith
