/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QaryEntropyRareErrors

open Real Set Filter InformationTheory
open scoped Topology Asymptotics

namespace MathlibExtTest.InformationTheory.QaryEntropyRareErrors

-- In the binary case the normalized ratio is also the ratio of the two quantities in nats.
example : Tendsto (fun p : ℝ ↦ binEntropy p / (p * log (1 / p))) (𝓝[>] 0) (𝓝 1) := by
  simpa only [qaryEntropy_two, Nat.cast_ofNat, div_div_div_cancel_right₀ (log_pos one_lt_two).ne']
    using tendsto_normalized_qaryEntropy_div_rare_term (q := 2) le_rfl

-- The comparison applies to a fixed larger alphabet and does not use the value of the
-- quotient at zero: both entropy and its leading term vanish at that point.
example : ((fun p : ℝ ↦ qaryEntropy 256 p / log 256) =Θ[𝓝[>] 0]
      (fun p ↦ p * log (1 / p) / log 256)) ∧
    qaryEntropy 256 0 / log 256 = 0 ∧ (0 : ℝ) * log (1 / 0) / log 256 = 0 := by
  refine ⟨?_, by simp⟩
  exact normalized_qaryEntropy_isTheta_rare_term (q := 256) (by decide)

end MathlibExtTest.InformationTheory.QaryEntropyRareErrors
