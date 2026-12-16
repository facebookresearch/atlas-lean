/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HammingJohnsonVariationalRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Tests for the Hamming and Johnson variational rates

The binary entropy in bits is $1$ at $1/2$. The wanted value at $\delta = 1/4$ is the combined
variational rate. The combined rate is also defined outside $0 < \delta < 1/2$: at $\delta = 1$ no
tuple meets the Johnson conditions, so $V_J(1) = 0$, every Hamming value is nonnegative, and
$V(1) = 0$.
-/

namespace MathlibExtTest.InformationTheory.HammingJohnsonVariationalRate

open _root_.InformationTheory

-- The binary entropy in bits is `1` at `1/2`.
example : binaryEntropyBits (1 / 2) = 1 := by
  rw [binaryEntropyBits, one_div, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

-- The wanted value is the combined rate.
example :
    (hammingJohnsonVariationalRate (1 / 4) (by norm_num) (by norm_num)).1 =
      combinedVariationalRate (1 / 4) :=
  rfl

-- Every Hamming value `h(a) - h(b)` with `0 ≤ b < a ≤ 1/2` is nonnegative.
lemma hammingVariationalRate_nonneg (δ : ℝ) : 0 ≤ hammingVariationalRate δ := by
  apply Real.sInf_nonneg
  rintro r ⟨a, b, hb, hba, ha, -, rfl⟩
  have hb' : b ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨hb, by norm_num at ha ⊢; linarith⟩
  have ha' : a ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨by linarith, by norm_num at ha ⊢; linarith⟩
  have h := Real.binEntropy_strictMonoOn.monotoneOn hb' ha' hba.le
  rw [binaryEntropyBits, binaryEntropyBits, sub_nonneg]
  gcongr

-- At `δ = 1` no tuple meets the Johnson conditions, since `1/2 < α < 1/2` is impossible.
lemma johnsonVariationalRate_one : johnsonVariationalRate 1 = 0 := by
  rw [johnsonVariationalRate]
  convert Real.sInf_empty with r
  refine ⟨fun ⟨α, β, γ, u, h⟩ => ?_, fun h => (Set.notMem_empty r h).elim⟩
  dsimp only at h
  linarith [h.1, h.2.1]

-- Outside the wanted's hypotheses: the combined rate at `δ = 1` is `0`.
example : combinedVariationalRate 1 = 0 := by
  rw [combinedVariationalRate, johnsonVariationalRate_one]
  exact min_eq_right (hammingVariationalRate_nonneg 1)

end MathlibExtTest.InformationTheory.HammingJohnsonVariationalRate
