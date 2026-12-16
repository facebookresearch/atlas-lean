/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Screening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Optimal two-type screening

The buyer privately knows the value of quality and reports a type, not an effort choice.
As in a direct private-values auction, a report concerns a valuation; it does not measure
costly effort. The seller evaluates profit at truthful reports under weak individual
rationality and weak incentive compatibility; this does not require every best response
to be truthful.

## Main results

* `incentiveCompatible_iff_paymentDifference` and `qL_le_qH_of_incentiveCompatible`:
  the two price bounds imply monotonicity when types are strictly ordered.
* `informationRent_le_utility_high` and `secondBestMenu_utility_high`:
  a lower bound on the high type's information rent, attained at the candidate menu.
* `secondBestMenu_optimal`: for `θL < θH`, positive `pL` and `pH` with `pL + pH = 1`, and
  `pH * (θH - θL) ≤ pL * θL`, the candidate is feasible and maximizes seller profit over
  all feasible menus. Low-type participation and high-type IC give an upper bound at fixed
  qualities; its gap from the candidate's profit is a sum of weighted squares.

## References

* MIT OpenCourseWare, *Lectures on the Theory of Contracts*, 14.124 (Spring 2017),
  §3.2.1, pp. 49–50, derives the two-type screening conditions. In §3.3.1, “The Basic Model,”
  p. 76 (lecture-notes PDF p. 32), the one-period example takes cost `q² / 2` and utility
  `θq - t`. Its high quality is `θH`; its low quality is `θL - (p / (1 - p)) * (θH - θL)`,
  where `p = pH` and `1 - p = pL`. Here the served region includes equality at zero low quality.
  The two-period result in §3.3.2 is not used.
* P. Bolton and M. Dewatripont, *Contract Theory*, MIT Press (2005), §2.1, for background
  on adverse selection and nonlinear pricing.
-/

@[expose] public section

namespace MathlibExt.Economics.Screening

/-- Holding the menu fixed, the high type's gain from trading up minus the low type's gain is
`(θH - θL) * (qH - qL)`. -/
theorem utility_increasingDifferences_eq (θL θH : ℝ) (m : Menu) :
    (utility θH m.qH m.tH - utility θH m.qL m.tL) -
      (utility θL m.qH m.tH - utility θL m.qL m.tL) = (θH - θL) * (m.qH - m.qL) := by
  unfold utility
  ring

/-- With ordered types and qualities, the high type's gain from the high contract is
at least the low type's gain, regardless of the payments. -/
theorem utility_increasingDifferences {θL θH : ℝ} {m : Menu} (hθ : θL ≤ θH)
    (hq : m.qL ≤ m.qH) :
    utility θL m.qH m.tH - utility θL m.qL m.tL ≤
      utility θH m.qH m.tH - utility θH m.qL m.tL := by
  apply le_of_sub_nonneg
  rw [utility_increasingDifferences_eq]
  exact mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hq)

/-- With strictly ordered types and qualities, the high type strictly gains more
from trading up. The payment increment cancels in the comparison. -/
theorem utility_strictIncreasingDifferences {θL θH : ℝ} {m : Menu} (hθ : θL < θH)
    (hq : m.qL < m.qH) :
    utility θL m.qH m.tH - utility θL m.qL m.tL <
      utility θH m.qH m.tH - utility θH m.qL m.tL := by
  apply lt_of_sub_pos
  rw [utility_increasingDifferences_eq]
  exact mul_pos (sub_pos.mpr hθ) (sub_pos.mpr hq)

/-- With `Δq = qH - qL`, the menu is incentive compatible if and only if its payment increment
satisfies `θL * Δq ≤ tH - tL ≤ θH * Δq`. This equivalence needs no type or quality ordering. -/
theorem incentiveCompatible_iff_paymentDifference (θL θH : ℝ) (m : Menu) :
    IncentiveCompatible θL θH m ↔
      θL * (m.qH - m.qL) ≤ m.tH - m.tL ∧ m.tH - m.tL ≤ θH * (m.qH - m.qL) := by
  simp only [IncentiveCompatible, utility, mul_sub]
  constructor
  · rintro ⟨hH, hL⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hL, hH⟩
    exact ⟨by linarith, by linarith⟩

/-- Strictly ordered buyer types force weakly ordered qualities in an incentive-compatible menu. -/
theorem qL_le_qH_of_incentiveCompatible {θL θH : ℝ} {m : Menu} (hθ : θL < θH)
    (hic : IncentiveCompatible θL θH m) : m.qL ≤ m.qH := by
  have ⟨hL, hH⟩ := (incentiveCompatible_iff_paymentDifference θL θH m).mp hic
  by_contra! hq
  have h := mul_lt_mul_of_pos_left (sub_neg.mpr hq) (sub_pos.mpr hθ)
  linarith

/-- Low-type participation and high-type incentive compatibility alone imply the
high type's information rent is at least the type gap times the low quality. -/
theorem informationRent_le_utility_high {θL θH : ℝ} {m : Menu}
    (hirL : 0 ≤ utility θL m.qL m.tL)
    (hicH : utility θH m.qL m.tL ≤ utility θH m.qH m.tH) :
    (θH - θL) * m.qL ≤ utility θH m.qH m.tH := by
  unfold utility at *
  linarith

/-- At the candidate menu, the high type's truthful utility equals `(θH - θL) * qL`, where
`qL` is the quality offered to the low type. -/
theorem secondBestMenu_utility_high (θL θH pL pH : ℝ) :
    utility θH (secondBestMenu θL θH pL pH).qH (secondBestMenu θL θH pL pH).tH =
      (θH - θL) * (secondBestMenu θL θH pL pH).qL := by
  have ⟨hirL, hicH⟩ := secondBestMenu_binding θL θH pL pH
  rw [← hicH]
  unfold utility at *
  linarith

/-- For `pL > 0`, the untruncated candidate has `qL ≥ 0` if and only if
`pH * (θH - θL) ≤ pL * θL`. -/
theorem secondBestMenu_qL_nonneg_iff {θL θH pL pH : ℝ} (hpL : 0 < pL) :
    0 ≤ (secondBestMenu θL θH pL pH).qL ↔ pH * (θH - θL) ≤ pL * θL := by
  change 0 ≤ θL - pH / pL * (θH - θL) ↔ pH * (θH - θL) ≤ pL * θL
  rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hpL, mul_comm θL pL]

/-- A feasible menu has nonnegative quantities and satisfies both types' participation and
truthful-reporting constraints. -/
def FeasibleMenu (θL θH : ℝ) (m : Menu) : Prop :=
  0 ≤ m.qL ∧ 0 ≤ m.qH ∧ IndividuallyRational θL θH m ∧ IncentiveCompatible θL θH m

/-- If `θL < θH`, `0 < pL`, `0 ≤ pH` and `pH * (θH - θL) ≤ pL * θL`, the candidate has
nonnegative qualities and satisfies both types' participation and incentive constraints. -/
theorem secondBestMenu_feasible {θL θH pL pH : ℝ} (hθ : θL < θH)
    (hpL : 0 < pL) (hpH : 0 ≤ pH) (hreg : pH * (θH - θL) ≤ pL * θL) :
    FeasibleMenu θL θH (secondBestMenu θL θH pL pH) := by
  have hqL := (secondBestMenu_qL_nonneg_iff hpL).mpr hreg
  have hqH : 0 ≤ (secondBestMenu θL θH pL pH).qH := by
    change 0 ≤ θH
    change 0 ≤ θL - pH / pL * (θH - θL) at hqL
    have hdist := mul_nonneg (div_nonneg hpH hpL.le) (sub_nonneg.mpr hθ.le)
    linarith
  exact ⟨hqL, hqH, secondBestMenu_ir_ic hθ hpL hpH hreg⟩

/-- Expected seller profit at truthful reports under quadratic production cost `q² / 2`.
The buyer pays `t` to the seller. The weights are probabilities in the optimization theorem. -/
noncomputable def sellerProfit (pL pH : ℝ) (m : Menu) : ℝ :=
  pL * (m.tL - m.qL ^ 2 / 2) + pH * (m.tH - m.qH ^ 2 / 2)

/-- Profit plus the two relaxed constraint slacks equals profit at binding transfers for the
same quantities. Normalization makes the coefficient on low-type utility one. -/
private theorem sellerProfit_add_slacks_eq (θL θH pL pH : ℝ) (m : Menu)
    (hpL : pL ≠ 0) (hprob : pL + pH = 1) :
    sellerProfit pL pH m + utility θL m.qL m.tL +
        pH * (utility θH m.qH m.tH - utility θH m.qL m.tL) =
      pL * ((secondBestMenu θL θH pL pH).qL * m.qL - m.qL ^ 2 / 2) +
        pH * (θH * m.qH - m.qH ^ 2 / 2) := by
  have hcancel : pL * (pH / pL * (θH - θL)) = pH * (θH - θL) := by
    rw [← mul_assoc, mul_comm pL (pH / pL), div_mul_cancel₀ _ hpL]
  simp only [sellerProfit, utility, secondBestMenu]
  linear_combination m.qL * hcancel - (θL * m.qL - m.tL) * hprob

/-- Suppose `pL ≠ 0`, `0 ≤ pH` and `pL + pH = 1`. If the low type participates and the high
type weakly prefers its own contract to the low contract, seller profit is at most the profit
obtained by making both constraints bind at the same qualities. -/
theorem sellerProfit_le_bindingTransfers {θL θH pL pH : ℝ} {m : Menu}
    (hpL : pL ≠ 0) (hpH : 0 ≤ pH) (hprob : pL + pH = 1)
    (hirL : 0 ≤ utility θL m.qL m.tL)
    (hicH : utility θH m.qL m.tL ≤ utility θH m.qH m.tH) :
    sellerProfit pL pH m ≤
      pL * ((secondBestMenu θL θH pL pH).qL * m.qL - m.qL ^ 2 / 2) +
        pH * (θH * m.qH - m.qH ^ 2 / 2) := by
  have hic := mul_nonneg hpH (sub_nonneg.mpr hicH)
  linarith only [sellerProfit_add_slacks_eq θL θH pL pH m hpL hprob, hirL, hic]

/-- At the candidate's binding transfers, the gap from any pair of qualities in the
relaxed objective is the sum of two weighted squares. -/
private theorem secondBestMenu_sub_bindingTransfers (θL θH pL pH : ℝ) (m : Menu)
    (hpL : pL ≠ 0) (hprob : pL + pH = 1) :
    let best := secondBestMenu θL θH pL pH
    sellerProfit pL pH best -
        (pL * (best.qL * m.qL - m.qL ^ 2 / 2) + pH * (θH * m.qH - m.qH ^ 2 / 2)) =
      pL * (m.qL - best.qL) ^ 2 / 2 + pH * (m.qH - best.qH) ^ 2 / 2 := by
  let best := secondBestMenu θL θH pL pH
  have ⟨hl, hh⟩ := secondBestMenu_binding θL θH pL pH
  have hb := sellerProfit_add_slacks_eq θL θH pL pH best hpL hprob
  change utility θL best.qL best.tL = 0 at hl
  change utility θH best.qL best.tL = utility θH best.qH best.tH at hh
  simp only [hl, hh, sub_self, mul_zero, add_zero] at hb
  change sellerProfit pL pH best - _ = _
  rw [hb, show best.qH = θH from rfl]
  ring

/-- If `θL < θH`, `pL > 0`, `pH > 0`, `pL + pH = 1` and `pH * (θH - θL) ≤ pL * θL`, the
candidate is feasible and maximizes truthful-report seller profit over all feasible menus. -/
theorem secondBestMenu_optimal {θL θH pL pH : ℝ} (hθ : θL < θH) (hpL : 0 < pL)
    (hpH : 0 < pH) (hprob : pL + pH = 1) (hreg : pH * (θH - θL) ≤ pL * θL) :
    FeasibleMenu θL θH (secondBestMenu θL θH pL pH) ∧
      ∀ m : Menu, FeasibleMenu θL θH m →
        sellerProfit pL pH m ≤ sellerProfit pL pH (secondBestMenu θL θH pL pH) := by
  refine ⟨secondBestMenu_feasible hθ hpL hpH.le hreg, ?_⟩
  intro m hm
  rcases hm with ⟨_, _, ⟨hirL, _⟩, ⟨hicH, _⟩⟩
  have hbound := sellerProfit_le_bindingTransfers hpL.ne' hpH.le hprob hirL hicH
  have hgap := secondBestMenu_sub_bindingTransfers θL θH pL pH m hpL.ne' hprob
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hL := div_nonneg (mul_nonneg hpL.le (sq_nonneg
    (m.qL - (secondBestMenu θL θH pL pH).qL))) htwo
  have hH := div_nonneg (mul_nonneg hpH.le (sq_nonneg
    (m.qH - (secondBestMenu θL θH pL pH).qH))) htwo
  linarith only [hbound, hgap, hL, hH]

/-- The candidate's high quality `θH` maximizes `θH * q - q² / 2` over all real `q`.
This is the unconstrained full-information benchmark; when `θH < 0` it is not a feasible
nonnegative quality. -/
theorem secondBestMenu_qH_efficient (θL θH pL pH q : ℝ) :
    θH * q - q ^ 2 / 2 ≤
      θH * (secondBestMenu θL θH pL pH).qH - (secondBestMenu θL θH pL pH).qH ^ 2 / 2 := by
  change θH * q - q ^ 2 / 2 ≤ θH * θH - θH ^ 2 / 2
  nlinarith only [sq_nonneg (q - θH)]

/-- With `θL < θH`, `pL > 0` and `pH > 0`, the untruncated candidate's low quality is
strictly below `θL`, the unconstrained full-information quality for the low type. -/
theorem secondBestMenu_qL_lt_type {θL θH pL pH : ℝ} (hθ : θL < θH)
    (hpL : 0 < pL) (hpH : 0 < pH) : (secondBestMenu θL θH pL pH).qL < θL := by
  change θL - pH / pL * (θH - θL) < θL
  exact sub_lt_self _ (mul_pos (div_pos hpH hpL) (sub_pos.mpr hθ))

/-- For `pL > 0`, the untruncated candidate has `qL < 0` if and only if
`pL * θL < pH * (θH - θL)`. This does not characterize the constrained optimum there. -/
theorem secondBestMenu_qL_neg_iff {θL θH pL pH : ℝ} (hpL : 0 < pL) :
    (secondBestMenu θL θH pL pH).qL < 0 ↔ pL * θL < pH * (θH - θL) := by
  simpa only [not_le] using not_congr (secondBestMenu_qL_nonneg_iff (θL := θL) (θH := θH)
    (pH := pH) hpL)

end MathlibExt.Economics.Screening
