/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.TwoValueBuyerCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the certificate of the buyer with value 1 or 3

Kernel-evaluated checker verdicts for each accepted and rejected input, the gap thresholds, the
menu bridge on a menu with a negative charge, and the certified bounds applied to competitors.
-/

namespace DomainsTest.Economics.MechanismDesign.TwoValueBuyerCertificate

open MathlibExt.Economics.Screening MathlibExt.Economics.TwoValueBuyer
open MathlibExt.Economics.TwoValueBuyerCertificate
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP
open Matrix

/-! ### Checker verdicts -/

example : checks prior primalThree dualThree 0 = true := by decide +kernel
example : checks prior primalFull dualThree 0 = false := by decide +kernel
example : checks prior primalOne dualThree 0 = false := by decide +kernel
example : checks prior primalOne dualThree (1 / 2) = true := by decide +kernel
example : checks prior primalThree dualNoParticipation 0 = false := by decide +kernel
example : checks prior primalThree dualNegative 0 = false := by decide +kernel
example : checks (-prior) primalThree dualThree 0 = false := by decide +kernel
example : checks prior primalMalformed dualThree 0 = false := by decide +kernel
example : checks quarterPrior primalThree dualThree 0 = false := by decide +kernel
example : checks quarterPrior primalOne dualQuarter 0 = true := by decide +kernel
example : checks prior primalOne dualQuarter 0 = false := by decide +kernel

/-- The switched certificate is rejected under the equal prior, by the every-dual theorem. -/
example : checks prior primalOne dualQuarter 0 = false := primalOne_rejected _

/-- Full extraction is rejected even with a huge gap budget. -/
example : checks prior primalFull dualThree 1000 = false := fullExtraction_rejected _ _

/-! ### Gap thresholds -/

example : checks prior primalOne dualThree (3 / 4) = true :=
  (primalOne_accepted_iff _).2 (by norm_num)

example : checks prior primalOne dualThree (1 / 4) = false := by
  cases h : checks prior primalOne dualThree (1 / 4)
  · rfl
  · have := (primalOne_accepted_iff _).1 h
    norm_num at this

example : checks quarterPrior primalThree dualQuarter (1 / 4) = true :=
  (quarter_primalThree_accepted_iff _).2 le_rfl

example : checks quarterPrior primalThree dualQuarter (1 / 5) = false := by
  cases h : checks quarterPrior primalThree dualQuarter (1 / 5)
  · rfl
  · have := (quarter_primalThree_accepted_iff _).1 h
    norm_num at this

/-! ### The menu bridge and the certified bounds -/

/-- A menu that pays the low type: probability menu, individually rational, incentive
compatible. -/
private theorem payLow_valid :
    ProbabilityMenu ⟨0, -1, 1, 2⟩ ∧ IndividuallyRational 1 3 ⟨0, -1, 1, 2⟩ ∧
      IncentiveCompatible 1 3 ⟨0, -1, 1, 2⟩ := by
  simp only [ProbabilityMenu, IndividuallyRational, IncentiveCompatible,
    MathlibExt.Economics.Screening.utility]
  norm_num

/-- Its compiled rule, with a negative charge, is a feasible rule of the real instance. -/
example : IsFeasibleRule dsicReq ((buyerInstance prior).map (Rat.castHom ℝ))
    (ruleQ ![0, 1]) (ruleT ![-1, 2]) :=
  (isFeasibleRule_menu_iff prior ⟨0, -1, 1, 2⟩).2 payLow_valid

/-- The certified bound applies to a menu that pays the low type. -/
example : revenue ⟨0, -1, 1, 2⟩ ≤ 3 / 2 :=
  revenue_le_of_certificate.2.2.2 _ payLow_valid.1 payLow_valid.2.1 payLow_valid.2.2

/-- The certified bound and the algebraic bound agree on the same statement. -/
example (m : Menu) (hm : ProbabilityMenu m) (hir : IndividuallyRational 1 3 m)
    (hic : IncentiveCompatible 1 3 m) :
    revenue m ≤ 3 / 2 ∧ revenue m ≤ 3 / 2 :=
  ⟨revenue_le_of_certificate.2.2.2 m hm hir hic, revenue_le m hm hir hic⟩

/-- The dual value of the accepted certificate is `3 / 2`. -/
example : ((finRhs dsicReq (buyerInstance prior) eR ⬝ᵥ dualThree : ℚ) : ℝ) = 3 / 2 :=
  revenue_le_of_certificate.2.2.1

/-- The rejected full-extraction primal is individually rational in the compiled semantics. -/
example : IsExPostIR ((buyerInstance prior).map (Rat.castHom ℝ))
    (decodeQ (realPoint eC primalFull)) (decodeT (realPoint eC primalFull)) :=
  decode_primalFull_individuallyRational.2.2

/-- The compiled rule of full extraction is not dominant-strategy incentive compatible. -/
example : ¬ IsFeasibleRule dsicReq ((buyerInstance prior).map (Rat.castHom ℝ))
    (ruleQ ![1, 1]) (ruleT ![1, 3]) := fun h =>
  fullExtraction_not_incentiveCompatible ((isFeasibleRule_menu_iff prior fullExtraction).1 h).2.2

/-- Under the switched prior the posted price `3` earns `3 / 4`, below the certified `1`. -/
example : revenueAt (3 / 4) (1 / 4) postedThree = 3 / 4 ∧
    revenueAt (3 / 4) (1 / 4) postedThree < 1 ∧ revenueAt (3 / 4) (1 / 4) postedThree ≤ 1 := by
  refine ⟨revenueAt_quarter.2, ?_, quarter_revenueAt_le_of_certificate _ postedThree_probabilityMenu
    postedThree_individuallyRational postedThree_incentiveCompatible⟩
  rw [revenueAt_quarter.2]
  norm_num

end DomainsTest.Economics.MechanismDesign.TwoValueBuyerCertificate
