/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.LowerProof
import Mathlib.Tactic.NormNum

/-! # Tests for the lower half of the sharp anonymous-pricing constant `C*`

Instantiates `jqTheorem1Lower` at `ε = 1 / 2` retaining the full AP upper bound,
`IsBayesOptimalCandidate` witness, and revenue lower bound, and guards with `#guard_msgs` that
`jinTriangularLowerFamily` and `jqTheorem1Lower` depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.LowerProof

open MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

private theorem lower_witness_half :
    ∃ (n : ℕ) (μ : Fin n → Measure ℝ), (∀ i, IsRegular (μ i)) ∧
      ∃ A > 0, (∀ p, 0 ≤ p → apRevenueAt μ p ≤ A) ∧
        ∃ M : Mechanism n, M.IsBayesOptimalCandidate μ ∧
          (AnonymousPricingConstant.cStar - 1 / 2) * A ≤ M.revenue μ :=
  jqTheorem1Lower (1 / 2) (by norm_num)

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.jinTriangularLowerFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jinTriangularLowerFamily

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.jqTheorem1Lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jqTheorem1Lower

end MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.LowerProof
