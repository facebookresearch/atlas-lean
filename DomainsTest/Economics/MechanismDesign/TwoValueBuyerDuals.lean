/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.TwoValueBuyerDuals
meta import Domains.Economics.MechanismDesign.TwoValueBuyerDuals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-value buyer optimal-dual characterization

Positive checks across endpoints, interior points, arbitrary real parameters in `[1 / 4, 1 / 2]`,
and exact rational checker verdicts; adversarial checks outside `[1 / 4, 1 / 2]`, with nonzero
slack weight `IC(L→H)`, with nonzero paired `N⁻` shifts in the 8-row displayed LP, and with
nonzero diagonal `0 ≤ 0` multipliers in the unreduced `SingleBuyerLP` array.
-/

namespace DomainsTest.Economics.MechanismDesign.TwoValueBuyerDuals

open MathlibExt.Analysis.Convex
open MathlibExt.Economics.TwoValueBuyerCertificate
open MathlibExt.Economics.TwoValueBuyerDuals
open MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP

/-! ### Positive checks: endpoints, interior points, and rational checker verdicts -/

#guard RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
    displayPrimalThree (displayDualAtQ (1 / 4)) 0
#guard RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
    displayPrimalThree (displayDualAtQ (1 / 3)) 0
#guard RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
    displayPrimalThree (displayDualAtQ (1 / 2)) 0
#guard !RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
    displayPrimalThree (displayDualAtQ (1 / 5)) 0
#guard !RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
    displayPrimalThree (displayDualAtQ (3 / 5)) 0

#guard checks values prior primalThree (dualAtQ (1 / 4)) 0
#guard checks values prior primalThree (dualAtQ (3 / 8)) 0
#guard checks values prior primalThree (dualAtQ (1 / 2)) 0
#guard !checks values prior primalThree (dualAtQ (1 / 5)) 0
#guard !checks values prior primalThree (dualAtQ (3 / 5)) 0

/-- The upper endpoint `s = 1 / 2` reproduces `TwoValueBuyerCertificate.dualThree` (zero weight
on `IR(H)`). -/
example : dualAtQ (1 / 2) = dualThree ∧
    dualAtR (1 / 2) (rowEquiv 2 (.inr (.inl 1))) = 0 := by
  exact ⟨dualAtQ_half, by simp [dualAtR]⟩

/-- The lower endpoint `s = 1 / 4` has `(IR(L), IR(H), IC(H→L)) = (3 / 4, 1 / 4, 1 / 4)`. -/
example :
    displayDualAt (1 / 4) = ![0, 0, 3 / 2, 0, 3 / 4, 1 / 4, 1 / 4, 0] ∧
      IsDisplayOptimalDual (displayDualAt (1 / 4)) := by
  refine ⟨?_, (isDisplayOptimalDual_zeroNegNorm_iff _ (by simp [displayDualAt])
    (by simp [displayDualAt])).2 ⟨1 / 4, by norm_num, by norm_num, rfl⟩⟩
  funext r
  fin_cases r <;> norm_num [displayDualAt]

/-- Every real `s ∈ [1 / 4, 1 / 2]` (rational or irrational) yields an optimal dual in both
formulations. -/
example (s : ℝ) (hlo : 1 / 4 ≤ s) (hhi : s ≤ 1 / 2) :
    IsDisplayOptimalDual (displayDualAt s) ∧ IsSingleBuyerOptimalDual (dualAtR s) :=
  ⟨(isDisplayOptimalDual_zeroNegNorm_iff _ (by simp [displayDualAt]) (by simp [displayDualAt])).2
      ⟨s, hlo, hhi, rfl⟩,
    (isSingleBuyerOptimalDual_zeroDiag_iff _ (by simp [dualAtR]) (by simp [dualAtR])).2
      ⟨s, hlo, hhi, rfl⟩⟩

/-- An interior point `s = 3 / 8` is optimal in both formulations, and distinct from both
endpoints. -/
example :
    IsDisplayOptimalDual (displayDualAt (3 / 8)) ∧
      IsSingleBuyerOptimalDual (dualAtR (3 / 8)) ∧
      displayDualAt (3 / 8) ≠ displayDualAt (1 / 2) ∧
      displayDualAt (3 / 8) ≠ displayDualAt (1 / 4) := by
  refine ⟨(isDisplayOptimalDual_zeroNegNorm_iff _ (by simp [displayDualAt])
      (by simp [displayDualAt])).2 ⟨3 / 8, by norm_num, by norm_num, rfl⟩,
    (isSingleBuyerOptimalDual_zeroDiag_iff _ (by simp [dualAtR]) (by simp [dualAtR])).2
      ⟨3 / 8, by norm_num, by norm_num, rfl⟩, ?_, ?_⟩
  · intro h; have := congrFun h 6; norm_num [displayDualAt] at this
  · intro h; have := congrFun h 6; norm_num [displayDualAt] at this

/-- The exact rational checker accepts every rational `s ∈ [1 / 4, 1 / 2]` and rejects every
rational outside `[1 / 4, 1 / 2]`. -/
example :
    checks values prior primalThree (dualAtQ (7 / 20)) 0 = true ∧
      checks values prior primalThree (dualAtQ (24 / 100)) 0 = false ∧
      checks values prior primalThree (dualAtQ (51 / 100)) 0 = false := by
  refine ⟨(checks_dualAtQ_iff _).2 (by norm_num), ?_, ?_⟩
  · rw [Bool.eq_false_iff]; intro h; linarith [(checks_dualAtQ_iff _).1 h |>.1]
  · rw [Bool.eq_false_iff]; intro h; linarith [(checks_dualAtQ_iff _).1 h |>.2]

/-! ### Adversarial checks: outside the interval, slack row, and redundant rows -/

/-- Below `1 / 4`, `displayDualAt (1 / 5)` is not optimal (indeed not even dual-feasible). -/
example : ¬ IsDisplayOptimalDual (displayDualAt (1 / 5)) := by
  rw [isDisplayOptimalDual_iff]
  rintro ⟨-, -, -, hlo, -, -, -, -⟩
  norm_num [displayDualAt] at hlo

/-- Above `1 / 2`, `displayDualAt (3 / 5)` is not optimal (`y 5 = -1 / 10 < 0`). -/
example : ¬ IsDisplayOptimalDual (displayDualAt (3 / 5)) := by
  rw [isDisplayOptimalDual_iff]
  rintro ⟨-, -, -, -, hhi, -, -, -⟩
  norm_num [displayDualAt] at hhi

/-- Giving positive weight `1 / 8` to the slack row `IC(L→H)` breaks optimality in the 8-row
displayed LP (forcing `U_H ≥ 3 / 2 + 1 / 4 > 3 / 2`). -/
example : ¬ IsDisplayOptimalDual ![0, 0, 7 / 4, 0, 7 / 8, 1 / 8, 1 / 2, 1 / 8] := by
  rw [isDisplayOptimalDual_iff]
  rintro ⟨-, -, -, -, -, -, -, h7⟩
  norm_num at h7

/-- In the 8-row displayed LP, shifting both `(y 0, y 1)` by `1` and `(y 2, y 3)` by `2` gives an
optimal dual (via `isDisplayOptimalDual_iff_shift`) outside the zero-`N⁻` segment
`displayDualAt`. -/
example :
    IsDisplayOptimalDual ![1, 1, 7 / 2, 2, 5 / 6, 1 / 6, 1 / 3, 0] ∧
      ¬ ∃ s : ℝ, ![1, 1, 7 / 2, 2, 5 / 6, 1 / 6, 1 / 3, 0] = displayDualAt s := by
  refine ⟨?_, ?_⟩
  · rw [isDisplayOptimalDual_iff_shift]
    refine ⟨1 / 3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    funext r
    fin_cases r <;> norm_num
  · rintro ⟨s, hs⟩
    have := congrFun hs 1
    norm_num [displayDualAt] at this

/-- In the unreduced 8-row `SingleBuyerLP` array, putting weight `1` on the identically zero
diagonal row `IC(L→L)` is accepted at gap `0` and optimal, yet not of the form `dualAtR s`. -/
example :
    checks values prior primalThree
        (dualQ ![0, 3 / 2] ![1, 0] ![![1, 0], ![1 / 2, 0]]) 0 = true ∧
      IsSingleBuyerOptimalDual (fun r =>
        (dualQ ![0, 3 / 2] ![1, 0] ![![1, 0], ![1 / 2, 0]] r : ℝ)) ∧
      ¬ ∃ s : ℝ, (fun r => (dualQ ![0, 3 / 2] ![1, 0] ![![1, 0], ![1 / 2, 0]] r : ℝ)) =
        dualAtR s := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · have h := singleBuyer_diag_optimal (s := 1 / 2) (d0 := 1) (d1 := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1
    funext r
    rw [← (rowEquiv 2).apply_symm_apply r]
    rcases (rowEquiv 2).symm r with j | i | ⟨i, j⟩
    · fin_cases j <;> simp [dualQ]
    · fin_cases i
      · simp [dualQ]; norm_num
      · simp [dualQ]
    · fin_cases i <;> fin_cases j <;> simp [dualQ]
  · rintro ⟨s, hs⟩
    have := congrFun hs (rowEquiv 2 (.inr (.inr (0, 0))))
    simp [dualQ, dualAtR] at this

/-- Projecting a shifted optimal dual of the 8-row displayed LP gives a zero-diagonal optimal dual
of `SingleBuyerLP`. -/
example :
    IsSingleBuyerOptimalDual (projectDisplay ![1, 1, 3 / 2, 0, 1, 0, 1 / 2, 0]) ∧
      projectDisplay ![1, 1, 3 / 2, 0, 1, 0, 1 / 2, 0] = dualAtR (1 / 2) := by
  have hopt : IsDisplayOptimalDual ![1, 1, 3 / 2, 0, 1, 0, 1 / 2, 0] := by
    have h := display_negNorm_shift_optimal (s := 1 / 2) (tL := 1) (tH := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1
    funext r
    fin_cases r <;> norm_num
  refine ⟨projectDisplay_isSingleBuyerOptimalDual hopt, ?_⟩
  funext r
  rw [← (rowEquiv 2).apply_symm_apply r]
  rcases (rowEquiv 2).symm r with j | i | ⟨i, j⟩
  · fin_cases j <;> simp [projectDisplay, dualAtR]
  · fin_cases i
    · simp [projectDisplay, dualAtR]; norm_num
    · simp [projectDisplay, dualAtR]
  · fin_cases i <;> fin_cases j <;> simp [projectDisplay, dualAtR]

/-! ### Certificate replay in the displayed eight-row coordinates -/

/-- Corrupting only the high-to-low incentive multiplier leaves the posted-price primal
feasible but uncovers the positive high-charge column. -/
example :
    let y : Fin 8 → ℚ := ![0, 0, 3 / 2, 0, 1, 0, 0, 0]
    (Matrix.mulVec displayMatrix.transpose y 6 = 0) ∧ displayObj 6 = 1 / 2 ∧
      RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
        displayPrimalThree y 0 = false := by decide +kernel

/-- Zeroing the low-type participation multiplier instead uncovers the positive low-charge
column. It is the submitted dual, not the feasible primal, that is rejected. -/
example :
    let y : Fin 8 → ℚ := ![0, 0, 3 / 2, 0, 0, 0, 1 / 2, 0]
    (Matrix.mulVec displayMatrix.transpose y 4 = -(1 / 2)) ∧ displayObj 4 = 1 / 2 ∧
      RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
        displayPrimalThree y 0 = false := by decide +kernel

/-- Full extraction with values `1` and `3` satisfies both participation rows but violates
high-to-low incentive compatibility by `2` in the displayed matrix. -/
example :
    let x : Fin 8 → ℚ := ![1, 0, 1, 0, 1, 0, 3, 0]
    Matrix.mulVec displayMatrix x 4 = 0 ∧ Matrix.mulVec displayMatrix x 5 = 0 ∧
      Matrix.mulVec displayMatrix x 6 = 2 ∧
      RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
        x (displayDualAtQ (1 / 2)) 0 = false := by decide +kernel

/-- Rejecting the proposed dual does not make charges unbounded. With just high-type
participation and low-to-high incentive compatibility, both charges are at most `3`. -/
example (m : MathlibExt.Economics.Screening.Menu)
    (hm : MathlibExt.Economics.TwoValueBuyer.ProbabilityMenu m)
    (hir : 0 ≤ MathlibExt.Economics.Screening.utility 3 m.qH m.tH)
    (hic : MathlibExt.Economics.Screening.utility 1 m.qH m.tH ≤
      MathlibExt.Economics.Screening.utility 1 m.qL m.tL) :
    m.tH ≤ 3 ∧ m.tL ≤ 3 := by
  simp only [MathlibExt.Economics.Screening.utility] at hir hic
  obtain ⟨_, hl, _, hh⟩ := hm
  constructor <;> linarith

end DomainsTest.Economics.MechanismDesign.TwoValueBuyerDuals
