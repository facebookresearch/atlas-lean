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
exact rational checker verdicts, and real mechanism optimality for both the 8-row displayed LP
and the canonical 20-row compiled `FiniteSynthesisLP` two-value buyer LP. Adversarial checks cover
parameters outside `[1 / 4, 1 / 2]`, nonzero slack weight `IC(L→H)`, paired `N⁻` shifts,
free nonnegative weights on every inactive zero-row family (diagonal DSIC, always-allowed
forbidden outcome, disabled BIC, disabled interim IR), negative weights on zero rows and
normalization rows (including keep-column failure), the separation of the column conditions from
the sign condition, corrupted duals, and full extraction.
-/

namespace DomainsTest.Economics.MechanismDesign.TwoValueBuyerDuals

open MathlibExt.Analysis.Convex
open MathlibExt.Economics.TwoValueBuyerCertificate
open MathlibExt.Economics.TwoValueBuyerDuals
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP

/-! ### Dimensions and rational checker verdicts -/

#guard FinEnum.card (Row T1 (Fin 2)) == 20
#guard FinEnum.card (Col T1 (Fin 2)) == 8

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

#guard checks prior primalThree (canonicalDualAtQ (1 / 4)) 0
#guard checks prior primalThree (canonicalDualAtQ (3 / 8)) 0
#guard checks prior primalThree (canonicalDualAtQ (1 / 2)) 0
#guard checks prior primalThree dualThree 0
#guard !checks prior primalThree (canonicalDualAtQ (1 / 5)) 0
#guard !checks prior primalThree (canonicalDualAtQ (3 / 5)) 0

/-! ### Positive checks: endpoints, interior points, real segment, and mechanism optimality -/

/-- The upper endpoint `s = 1 / 2` reproduces `dualThree` and puts zero weight on `IR(H)`. -/
example :
    canonicalDualAtQ (1 / 2) = dualThree ∧
      canonicalDualAt (1 / 2) (eR (activeRow 2)) = 3 / 2 ∧
      canonicalDualAt (1 / 2) (eR (activeRow 4)) = 1 ∧
      canonicalDualAt (1 / 2) (eR (activeRow 5)) = 0 ∧
      canonicalDualAt (1 / 2) (eR (activeRow 6)) = 1 / 2 := by
  refine ⟨canonicalDualAtQ_half, ?_⟩
  simp [canonicalDualAt, extendToCanonical, displayDualAt, activeRowIdx_activeRow]
  norm_num

/-- The lower endpoint `s = 1 / 4` has `(IR(L), IR(H), IC(H→L)) = (3 / 4, 1 / 4, 1 / 4)`. -/
example :
    displayDualAt (1 / 4) = ![0, 0, 3 / 2, 0, 3 / 4, 1 / 4, 1 / 4, 0] ∧
      IsDisplayOptimalDual (displayDualAt (1 / 4)) ∧
      IsCanonicalOptimalDual (canonicalDualAt (1 / 4)) := by
  have hd : IsDisplayOptimalDual (displayDualAt (1 / 4)) :=
    (isDisplayOptimalDual_zeroNegNorm_iff _ (by simp [displayDualAt])
      (by simp [displayDualAt])).2 ⟨1 / 4, by norm_num, by norm_num, rfl⟩
  refine ⟨?_, hd, (extendToCanonical_isCanonicalOptimalDual_iff _).2 hd⟩
  funext r
  fin_cases r <;> norm_num [displayDualAt]

/-- Every real `s ∈ [1 / 4, 1 / 2]` (rational or irrational) yields an optimal dual in both
formulations. -/
example (s : ℝ) (hlo : 1 / 4 ≤ s) (hhi : s ≤ 1 / 2) :
    IsDisplayOptimalDual (displayDualAt s) ∧ IsCanonicalOptimalDual (canonicalDualAt s) := by
  have hd : IsDisplayOptimalDual (displayDualAt s) :=
    (isDisplayOptimalDual_zeroNegNorm_iff _ (by simp [displayDualAt]) (by simp [displayDualAt])).2
      ⟨s, hlo, hhi, rfl⟩
  exact ⟨hd, (extendToCanonical_isCanonicalOptimalDual_iff _).2 hd⟩

/-- An interior point `s = 3 / 8` is optimal in both formulations, and distinct from both
endpoints. -/
example :
    IsDisplayOptimalDual (displayDualAt (3 / 8)) ∧
      IsCanonicalOptimalDual (canonicalDualAt (3 / 8)) ∧
      displayDualAt (3 / 8) ≠ displayDualAt (1 / 2) ∧
      displayDualAt (3 / 8) ≠ displayDualAt (1 / 4) ∧
      canonicalDualAt (3 / 8) ≠ canonicalDualAt (1 / 2) := by
  have hd : IsDisplayOptimalDual (displayDualAt (3 / 8)) :=
    (isDisplayOptimalDual_zeroNegNorm_iff _ (by simp [displayDualAt])
      (by simp [displayDualAt])).2 ⟨3 / 8, by norm_num, by norm_num, rfl⟩
  refine ⟨hd, (extendToCanonical_isCanonicalOptimalDual_iff _).2 hd, ?_, ?_, ?_⟩
  · intro h; have := congrFun h 6; norm_num [displayDualAt] at this
  · intro h; have := congrFun h 6; norm_num [displayDualAt] at this
  · intro h
    have := congrFun h (eR (activeRow 6))
    simp [canonicalDualAt, extendToCanonical, displayDualAt, activeRowIdx_activeRow] at this
    norm_num at this

/-- Three instances of `canonical_checks_dualAtQ_iff` on the canonical compiled LP: the exact
rational checker accepts `s = 7 / 20` and rejects `s = 24 / 100` and `s = 51 / 100`. -/
example :
    checks prior primalThree (canonicalDualAtQ (7 / 20)) 0 = true ∧
      checks prior primalThree (canonicalDualAtQ (24 / 100)) 0 = false ∧
      checks prior primalThree (canonicalDualAtQ (51 / 100)) 0 = false := by
  refine ⟨(canonical_checks_dualAtQ_iff _).2 (by norm_num), ?_, ?_⟩
  · rw [Bool.eq_false_iff]; intro h; linarith [(canonical_checks_dualAtQ_iff _).1 h |>.1]
  · rw [Bool.eq_false_iff]; intro h; linarith [(canonical_checks_dualAtQ_iff _).1 h |>.2]

/-- The lower-endpoint certificate `s = 1 / 4` transfers to real mechanism optimality of posted
price `3` at revenue `3 / 2`. -/
example :
    IsOptimalRule dsicReq ((buyerInstance prior).map (Rat.castHom ℝ))
        (ruleQ ![MathlibExt.Economics.TwoValueBuyer.postedThree.qL,
          MathlibExt.Economics.TwoValueBuyer.postedThree.qH])
        (ruleT ![MathlibExt.Economics.TwoValueBuyer.postedThree.tL,
          MathlibExt.Economics.TwoValueBuyer.postedThree.tH]) ∧
      objective ((buyerInstance prior).map (Rat.castHom ℝ))
        (ruleQ ![MathlibExt.Economics.TwoValueBuyer.postedThree.qL,
          MathlibExt.Economics.TwoValueBuyer.postedThree.qH])
        (ruleT ![MathlibExt.Economics.TwoValueBuyer.postedThree.tL,
          MathlibExt.Economics.TwoValueBuyer.postedThree.tH]) = 3 / 2 :=
  canonical_optimalRule_of_dualAtQ (s := 1 / 4) (by norm_num) (by norm_num)

/-! ### Negative checks: outside `[1 / 4, 1 / 2]`, slack row, normalization shifts, and zero rows -/

/-- Below `1 / 4`, `displayDualAt (1 / 5)` and `canonicalDualAt (1 / 5)` are not optimal. -/
example : ¬ IsDisplayOptimalDual (displayDualAt (1 / 5)) ∧
    ¬ IsCanonicalOptimalDual (canonicalDualAt (1 / 5)) := by
  have hd : ¬ IsDisplayOptimalDual (displayDualAt (1 / 5)) := by
    rw [isDisplayOptimalDual_iff]
    rintro ⟨-, -, -, hlo, -, -, -, -⟩
    norm_num [displayDualAt] at hlo
  exact ⟨hd, fun hc => hd ((extendToCanonical_isCanonicalOptimalDual_iff _).1 hc)⟩

/-- Above `1 / 2`, `displayDualAt (3 / 5)` and `canonicalDualAt (3 / 5)` are not optimal. -/
example : ¬ IsDisplayOptimalDual (displayDualAt (3 / 5)) ∧
    ¬ IsCanonicalOptimalDual (canonicalDualAt (3 / 5)) := by
  have hd : ¬ IsDisplayOptimalDual (displayDualAt (3 / 5)) := by
    rw [isDisplayOptimalDual_iff]
    rintro ⟨-, -, -, -, hhi, -, -, -⟩
    norm_num [displayDualAt] at hhi
  exact ⟨hd, fun hc => hd ((extendToCanonical_isCanonicalOptimalDual_iff _).1 hc)⟩

/-- Giving positive weight `1 / 8` to the slack row `IC(L→H)` breaks optimality in both
formulations (forcing `U_H ≥ 3 / 2 + 1 / 4 > 3 / 2`). -/
example : ¬ IsDisplayOptimalDual ![0, 0, 7 / 4, 0, 7 / 8, 1 / 8, 1 / 2, 1 / 8] ∧
    ¬ IsCanonicalOptimalDual (extendToCanonical ![0, 0, 7 / 4, 0, 7 / 8, 1 / 8, 1 / 2, 1 / 8]) := by
  have hd : ¬ IsDisplayOptimalDual ![0, 0, 7 / 4, 0, 7 / 8, 1 / 8, 1 / 2, 1 / 8] := by
    rw [isDisplayOptimalDual_iff]
    rintro ⟨-, -, -, -, -, -, -, h7⟩
    norm_num at h7
  exact ⟨hd, fun hc => hd ((extendToCanonical_isCanonicalOptimalDual_iff _).1 hc)⟩

/-- Starting from `displayDualAt (1 / 3)`, shifting `(y 0, y 1)` by `1` and `(y 2, y 3)` by `2`
gives an optimal dual in both the 8-row displayed LP and the canonical 20-row LP outside the
zero-`N⁻` segments. -/
example :
    IsDisplayOptimalDual ![1, 1, 7 / 2, 2, 5 / 6, 1 / 6, 1 / 3, 0] ∧
      IsCanonicalOptimalDual (extendToCanonical ![1, 1, 7 / 2, 2, 5 / 6, 1 / 6, 1 / 3, 0]) ∧
      (¬ ∃ s : ℝ, ![1, 1, 7 / 2, 2, 5 / 6, 1 / 6, 1 / 3, 0] = displayDualAt s) ∧
      (¬ ∃ s : ℝ, extendToCanonical ![1, 1, 7 / 2, 2, 5 / 6, 1 / 6, 1 / 3, 0] =
        canonicalDualAt s) := by
  have hd : IsDisplayOptimalDual ![1, 1, 7 / 2, 2, 5 / 6, 1 / 6, 1 / 3, 0] := by
    rw [isDisplayOptimalDual_iff_shift]
    refine ⟨1 / 3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    funext r
    fin_cases r <;> norm_num
  have notDisplay : ¬ ∃ s : ℝ, ![1, 1, 7 / 2, 2, 5 / 6, 1 / 6, 1 / 3, 0] = displayDualAt s := by
    rintro ⟨s, hs⟩
    have := congrFun hs 1
    norm_num [displayDualAt] at this
  refine ⟨hd, (extendToCanonical_isCanonicalOptimalDual_iff _).2 hd, notDisplay, ?_⟩
  rintro ⟨s, hs⟩
  have hrest := congrArg restrictCanonical hs
  simp only [canonicalDualAt, restrictCanonical_extendToCanonical] at hrest
  exact notDisplay ⟨s, hrest⟩

/-- An unpaired normalization shift (`y 0 = 1, y 1 = 0`) breaks optimality (`U_L = 1 ≠ 0`). -/
example : ¬ IsCanonicalOptimalDual (extendToCanonical ![1, 0, 3 / 2, 0, 1, 0, 1 / 2, 0]) := by
  rw [extendToCanonical_isCanonicalOptimalDual_iff, isDisplayOptimalDual_iff]
  rintro ⟨-, hUL, -, -, -, -, -, -⟩
  norm_num at hUL

/-- Negative control on a paired negative normalization shift
(`TwoValueBuyerCertificate.dualNegative`): shifting both `(N⁺(L), N⁻(L))` of `dualThree` by
`-1 / 2` leaves `U_L = 0`, so every column still covers and `b ⬝ y = 3 / 2`
(`dualNegative_covers`). The sign condition fails on a coordinate, so the vector is not
dual-feasible and the checker rejects it; both facts are checked here. -/
example :
    checks prior primalThree dualNegative 0 = false ∧
      ¬ IsCanonicalDualFeasible (fun r => (dualNegative r : ℝ)) := by
  refine ⟨dualNegative_rejected, ?_⟩
  intro hf
  have hneg := hf.1 (eR (activeRow 0))
  rw [show activeRow 0 = .inl rL from rfl] at hneg
  simp only [dualNegative, dual, Function.comp_apply, Equiv.symm_apply_apply, rowWeights, rL,
    Matrix.cons_val_zero] at hneg
  norm_num at hneg

/-- Negative control on keep columns: an unpaired negative upper-normalization weight (`-1 / 2` on
`N⁺(L)`, `2` on `N⁺(H)`) violates the keep-column dual inequality `z_Lk` (`-1 / 2 < 0`) in
addition to failing `y ≥ 0`, and is rejected by the canonical checker. The next two examples
separate the two conditions. -/
private def negUpperQ : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  dual ![-1 / 2, 2] 0 ![1, 0] ![![0, 0], ![1 / 2, 0]]

example :
    Matrix.mulVec (Matrix.transpose (Matrix.map buyerFinMatrix (fun q : ℚ => (q : ℝ))))
        (fun r => (negUpperQ r : ℝ)) (eC (colPerm 1)) < (buyerFinObj (eC (colPerm 1)) : ℝ) ∧
      checks prior primalThree negUpperQ 0 = false ∧
      ¬ IsCanonicalDualFeasible (fun r => (negUpperQ r : ℝ)) := by
  have hlt : Matrix.mulVec (Matrix.transpose (Matrix.map buyerFinMatrix (fun q : ℚ => (q : ℝ))))
      (fun r => (negUpperQ r : ℝ)) (eC (colPerm 1)) < (buyerFinObj (eC (colPerm 1)) : ℝ) := by
    refine canonical_neg_upper_fails_keep (fun r => (negUpperQ r : ℝ)) ?_
    rw [show activeRow 0 = .inl rL from rfl, show activeRow 1 = .inr (.inl rL) from rfl]
    simp only [negUpperQ, dual, Function.comp_apply, Equiv.symm_apply_apply, rowWeights, rL,
      Matrix.cons_val_zero, Pi.zero_apply]
    norm_num
  exact ⟨hlt, by decide +kernel, fun hf => not_le_of_gt hlt (hf.2 (eC (colPerm 1)))⟩

/-- The column inequalities and the objective see only the normalization differences: replacing
the first pair `(0, 0)` of `displayDualAtQ (1 / 2)` by `(-1 / 2, -1 / 2)` leaves every column sum
and the objective unchanged, but the sign condition fails and the checker rejects. -/
example :
    let y : Fin 8 → ℚ := ![-1 / 2, -1 / 2, 3 / 2, 0, 1, 0, 1 / 2, 0]
    Matrix.mulVec displayMatrix.transpose y =
        Matrix.mulVec displayMatrix.transpose (displayDualAtQ (1 / 2)) ∧
      dotProduct displayRhs y = dotProduct displayRhs (displayDualAtQ (1 / 2)) ∧
      y 0 < 0 ∧
      RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
        displayPrimalThree y 0 = false ∧
      RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
        displayPrimalThree (displayDualAtQ (1 / 2)) 0 = true := by decide +kernel

/-- Conversely, a vector with every coordinate nonnegative can still have a negative net low
normalization weight: `(y 0, y 1) = (0, 1)` gives `U_L = -1`, which fails the low keep column, in
the displayed LP and, through `canonical_neg_upper_fails_keep`, in the canonical LP. -/
example :
    let y : Fin 8 → ℚ := ![0, 1, 3 / 2, 0, 1, 0, 1 / 2, 0]
    (∀ i, 0 ≤ y i) ∧ Matrix.mulVec displayMatrix.transpose y 1 = -1 ∧ displayObj 1 = 0 ∧
      RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
        displayPrimalThree y 0 = false := by decide +kernel

example :
    (∀ r, 0 ≤ extendToCanonical ![0, 1, 3 / 2, 0, 1, 0, 1 / 2, 0] r) ∧
      Matrix.mulVec (Matrix.transpose (Matrix.map buyerFinMatrix (fun q : ℚ => (q : ℝ))))
          (extendToCanonical ![0, 1, 3 / 2, 0, 1, 0, 1 / 2, 0]) (eC (colPerm 1)) <
        (buyerFinObj (eC (colPerm 1)) : ℝ) := by
  refine ⟨fun r => ?_, canonical_neg_upper_fails_keep _ ?_⟩
  · simp only [extendToCanonical]
    split
    · rename_i i _
      fin_cases i <;> norm_num
    · exact le_rfl
  · simp [extendToCanonical, activeRowIdx_activeRow]

/-- Helper: perturb a canonical rational dual by adding `w` on one specific `Row T1 (Fin 2)`. -/
private def addRowQ (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ) (j : Row T1 (Fin 2)) (w : ℚ) :
    Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  fun r => y r + if eR.symm r = j then w else 0

/-- Adding nonnegative weights on ALL four inactive zero-row families (diagonal DSIC `IC(L→L)`,
always-allowed forbidden outcome `(rL, 1)`, disabled BIC `⟨0, 1, 0⟩`, and disabled interim IR
`⟨0, 0⟩`) stays accepted at gap `0` and real-optimal, yet lies outside `canonicalDualAt`. -/
private def zeroRowPerturbedQ : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  addRowQ (addRowQ (addRowQ (addRowQ (canonicalDualAtQ (1 / 2))
    (.inr (.inr (.inr (.inl ⟨0, rL, 0⟩)))) 1)
    (.inr (.inr (.inl (rL, 1)))) 3)
    (.inr (.inr (.inr (.inr (.inr (.inl ⟨0, 1, 0⟩)))))) 4)
    (.inr (.inr (.inr (.inr (.inr (.inr ⟨0, 0⟩)))))) 5

#guard checks prior primalThree zeroRowPerturbedQ 0

example :
    IsCanonicalOptimalDual (fun r => (zeroRowPerturbedQ r : ℝ)) ∧
      restrictCanonical (fun r => (zeroRowPerturbedQ r : ℝ)) = displayDualAt (1 / 2) ∧
      ¬ ∃ s : ℝ, (fun r => (zeroRowPerturbedQ r : ℝ)) = canonicalDualAt s := by
  have hrest : restrictCanonical (fun r => (zeroRowPerturbedQ r : ℝ)) = displayDualAt (1 / 2) := by
    funext i
    have hq : zeroRowPerturbedQ (eR (activeRow i)) = displayDualAtQ (1 / 2) i := by
      simp only [zeroRowPerturbedQ, addRowQ, Equiv.symm_apply_apply, canonicalDualAtQ,
        extendToCanonicalQ, activeRowIdx_activeRow]
      have hne1 : activeRow i ≠ .inr (.inr (.inr (.inl ⟨0, rL, 0⟩))) := fun h => by
        have := congrArg activeRowIdx h
        rw [activeRowIdx_activeRow] at this
        simp [activeRowIdx, rL] at this
      have hne2 : activeRow i ≠ .inr (.inr (.inl (rL, 1))) := fun h => by
        have := congrArg activeRowIdx h
        rw [activeRowIdx_activeRow] at this
        simp [activeRowIdx] at this
      have hne3 : activeRow i ≠ .inr (.inr (.inr (.inr (.inr (.inl ⟨0, 1, 0⟩))))) := fun h => by
        have := congrArg activeRowIdx h
        rw [activeRowIdx_activeRow] at this
        simp [activeRowIdx] at this
      have hne4 : activeRow i ≠ .inr (.inr (.inr (.inr (.inr (.inr ⟨0, 0⟩))))) := fun h => by
        have := congrArg activeRowIdx h
        rw [activeRowIdx_activeRow] at this
        simp [activeRowIdx] at this
      simp [hne1, hne2, hne3, hne4]
    simpa [restrictCanonical, hq] using congrFun (cast_displayDualAtQ (1 / 2)) i
  have hopt : IsCanonicalOptimalDual (fun r => (zeroRowPerturbedQ r : ℝ)) := by
    rw [isCanonicalOptimalDual_iff_display, hrest]
    refine ⟨(isDisplayOptimalDual_zeroNegNorm_iff _ (by simp [displayDualAt])
      (by simp [displayDualAt])).2 ⟨1 / 2, by norm_num, by norm_num, rfl⟩, fun j hj => ?_⟩
    simp only [zeroRowPerturbedQ, addRowQ, Equiv.symm_apply_apply, canonicalDualAtQ,
      extendToCanonicalQ, hj, zero_add]
    split_ifs <;> norm_num
  refine ⟨hopt, hrest, ?_⟩
  rintro ⟨s, hs⟩
  have hdiag := congrFun hs (eR (.inr (.inr (.inr (.inl ⟨0, rL, 0⟩)))))
  simp only [zeroRowPerturbedQ, addRowQ, Equiv.symm_apply_apply, canonicalDualAtQ,
    extendToCanonicalQ, canonicalDualAt, extendToCanonical, activeRowIdx, rL] at hdiag
  norm_num at hdiag

/-- Negative control on zero rows: putting `-1` on the diagonal DSIC zero row `IC(L→L)` still
satisfies every column inequality `Aᵀ y ≥ c` and `b ⬝ y = 3 / 2`, yet fails `y ≥ 0`, fails
`IsCanonicalOptimalDual`, and is rejected by the rational checker. -/
private def negDiagQ : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  addRowQ (canonicalDualAtQ (1 / 2)) (.inr (.inr (.inr (.inl ⟨0, rL, 0⟩)))) (-1)

#guard !checks prior primalThree negDiagQ 0

example :
    (∀ c, (buyerFinObj c : ℝ) ≤
        Matrix.mulVec (Matrix.transpose (Matrix.map buyerFinMatrix (fun q : ℚ => (q : ℝ))))
          (fun r => (negDiagQ r : ℝ)) c) ∧
      dotProduct (fun r => (buyerFinRhs r : ℝ)) (fun r => (negDiagQ r : ℝ)) = 3 / 2 ∧
      ¬ IsCanonicalOptimalDual (fun r => (negDiagQ r : ℝ)) := by
  have hrest : restrictCanonical (fun r => (negDiagQ r : ℝ)) = displayDualAt (1 / 2) := by
    funext i
    have hq : negDiagQ (eR (activeRow i)) = displayDualAtQ (1 / 2) i := by
      simp only [negDiagQ, addRowQ, Equiv.symm_apply_apply, canonicalDualAtQ,
        extendToCanonicalQ, activeRowIdx_activeRow]
      have hne : activeRow i ≠ .inr (.inr (.inr (.inl ⟨0, rL, 0⟩))) := fun h => by
        have := congrArg activeRowIdx h
        rw [activeRowIdx_activeRow] at this
        simp [activeRowIdx, rL] at this
      simp [hne]
    simpa [restrictCanonical, hq] using congrFun (cast_displayDualAtQ (1 / 2)) i
  have hdisp := displayDualAt_feasible (s := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨fun c => ?_, ?_, ?_⟩
  · have hc : c = eC (colPerm (colPerm.symm (eC.symm c))) := by simp
    have hA := hdisp.1.2 (colPerm.symm (eC.symm c))
    rw [← objectiveCoeff_colPerm, Equiv.apply_symm_apply] at hA
    rw [hc, canonical_mulVec_transpose, hrest]
    simpa [buyerFinObj, finObjective] using hA
  · rw [canonical_dual_obj, hrest]
    exact hdisp.2
  · rw [isCanonicalOptimalDual_iff]
    rintro ⟨hy0, -⟩
    have hneg := hy0 (eR (.inr (.inr (.inr (.inl ⟨0, rL, 0⟩)))))
    simp only [negDiagQ, addRowQ, Equiv.symm_apply_apply, canonicalDualAtQ, extendToCanonicalQ,
      activeRowIdx, rL] at hneg
    norm_num at hneg

/-- Negative control on disabled BIC zero row: putting `-1` on a disabled BIC row is rejected by
the rational checker and fails `IsCanonicalOptimalDual`. -/
private def negBicQ : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  addRowQ (canonicalDualAtQ (1 / 2))
    (.inr (.inr (.inr (.inr (.inr (.inl ⟨0, 1, 0⟩)))))) (-1)

#guard !checks prior primalThree negBicQ 0

example : ¬ IsCanonicalOptimalDual (fun r => (negBicQ r : ℝ)) := by
  rw [isCanonicalOptimalDual_iff]
  rintro ⟨hy0, -⟩
  have hneg := hy0 (eR (.inr (.inr (.inr (.inr (.inr (.inl ⟨0, 1, 0⟩)))))))
  simp only [negBicQ, addRowQ, Equiv.symm_apply_apply, canonicalDualAtQ, extendToCanonicalQ,
    activeRowIdx] at hneg
  norm_num at hneg

#guard !checks prior primalThree (dual ![0, 3 / 2] 0 ![1, 0] ![![0, 0], ![0, 0]]) 0
#guard !checks prior primalThree (dual ![0, 3 / 2] 0 ![0, 0] ![![0, 0], ![1 / 2, 0]]) 0

/-- Negative control on canonical corrupted duals: zeroing `IC(H→L)` or `IR(L)` on the canonical
compiled LP fails dual feasibility and causes the rational checker to reject. -/
example :
    ¬ IsCanonicalDualFeasible
        (fun r => (dual ![0, 3 / 2] 0 ![1, 0] ![![0, 0], ![0, 0]] r : ℝ)) ∧
      ¬ IsCanonicalDualFeasible
        (fun r => (dual ![0, 3 / 2] 0 ![0, 0] ![![0, 0], ![1 / 2, 0]] r : ℝ)) := by
  constructor
  · rw [isCanonicalDualFeasible_iff, isDisplayDualFeasible_iff]
    rintro ⟨⟨-, -, -, -, -, -, hH⟩, -⟩
    simp only [restrictCanonical, dual, Function.comp_apply, Equiv.symm_apply_apply,
      show activeRow 5 = .inr (.inr (.inr (.inr (.inl (0, rH))))) from rfl,
      show activeRow 6 = .inr (.inr (.inr (.inl ⟨0, rH, 0⟩))) from rfl,
      show activeRow 7 = .inr (.inr (.inr (.inl ⟨0, rL, 1⟩))) from rfl,
      rowWeights, rL, rH] at hH
    norm_num at hH
  · rw [isCanonicalDualFeasible_iff, isDisplayDualFeasible_iff]
    rintro ⟨⟨-, -, -, -, -, hL, -⟩, -⟩
    simp only [restrictCanonical, dual, Function.comp_apply, Equiv.symm_apply_apply,
      show activeRow 4 = .inr (.inr (.inr (.inr (.inl (0, rL))))) from rfl,
      show activeRow 6 = .inr (.inr (.inr (.inl ⟨0, rH, 0⟩))) from rfl,
      show activeRow 7 = .inr (.inr (.inr (.inl ⟨0, rL, 1⟩))) from rfl,
      rowWeights, rL, rH] at hL
    norm_num at hL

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

/-- In a probability menu, high-type participation and low-to-high incentive compatibility bound
both charges above by `3`. Rejecting a proposed dual does not remove that upper bound. -/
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
