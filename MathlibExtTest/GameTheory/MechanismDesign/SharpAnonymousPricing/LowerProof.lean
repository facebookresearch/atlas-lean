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

Instantiates `jqTheorem1Lower` at `ε = 1 / 2` to confirm the witness signature directly and guards
with `#guard_msgs` that `jinTriangularLowerFamily` and `jqTheorem1Lower` depend only on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.LowerProof

open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

private theorem lower_witness_half : ∃ (_n : ℕ) (B : ℝ), 0 < B := by
  obtain ⟨n, _, _, B, hB, _⟩ := jqTheorem1Lower (1 / 2) (by norm_num)
  exact ⟨n, B, hB⟩

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.jinTriangularLowerFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jinTriangularLowerFamily

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.jqTheorem1Lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jqTheorem1Lower

end MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.LowerProof
