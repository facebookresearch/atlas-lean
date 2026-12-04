/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.TwoValueBuyerCertificate
meta import Domains.Economics.MechanismDesign.TwoValueBuyerCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the certificate of the buyer with value 1 or 3

Evaluated checker verdicts for each accepted and rejected input, and the certified bound
applied to a competitor with a negative charge.
-/

namespace DomainsTest.Economics.MechanismDesign.TwoValueBuyerCertificate

open MathlibExt.Economics.Screening MathlibExt.Economics.TwoValueBuyer
open MathlibExt.Economics.TwoValueBuyerCertificate
open MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP

#guard checks values prior primalThree dualThree 0
#guard !checks values prior primalFull dualThree 0
#guard !checks values prior primalOne dualThree 0
#guard checks values prior primalOne dualThree (1 / 2)
#guard !checks values prior primalThree dualNoParticipation 0
#guard !checks values prior primalThree dualNegative 0
#guard !checks values (-prior) primalThree dualThree 0
#guard !checks values prior primalMalformed dualThree 0
#guard !checks values quarterPrior primalThree dualThree 0
#guard checks values quarterPrior primalOne dualQuarter 0
#guard !checks values prior primalOne dualQuarter 0

/-- The switched certificate is rejected under the equal prior. -/
example : checks values prior primalOne dualQuarter 0 = false := primalOne_rejected _

/-- Full extraction is rejected even with a huge gap budget. -/
example : checks values prior primalFull dualThree 1000 = false := fullExtraction_rejected _ _

/-- The certified bound applies to a menu that pays the low type. -/
example : revenue ⟨0, -1, 1, 2⟩ ≤ 3 / 2 := by
  refine revenue_le_of_certificate.2.2.2 _ ?_ ?_ ?_ <;>
    simp only [ProbabilityMenu, IndividuallyRational, IncentiveCompatible, utility] <;> norm_num

/-- The certified bound and the algebraic bound agree on the same statement. -/
example (m : Menu) (hm : ProbabilityMenu m) (hir : IndividuallyRational 1 3 m)
    (hic : IncentiveCompatible 1 3 m) :
    revenue m ≤ 3 / 2 ∧ revenue m ≤ 3 / 2 :=
  ⟨revenue_le_of_certificate.2.2.2 m hm hir hic, revenue_le m hm hir hic⟩

/-- The dual value of the accepted certificate is `3 / 2`. -/
example : dotProduct (fun r => (rhs 2 r : ℝ)) (fun r => (dualThree r : ℝ)) = 3 / 2 :=
  revenue_le_of_certificate.2.2.1

/-- The rejected full-extraction primal is individually rational in the compiled semantics. -/
example : (decode fun c => (primalFull c : ℝ)).IndividuallyRational (fun i => (values i : ℝ)) :=
  decode_primalFull_individuallyRational.2

end DomainsTest.Economics.MechanismDesign.TwoValueBuyerCertificate
