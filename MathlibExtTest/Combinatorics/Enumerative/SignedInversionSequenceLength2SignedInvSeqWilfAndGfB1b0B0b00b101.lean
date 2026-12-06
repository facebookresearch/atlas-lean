/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b101

/-!
# Tests for signed inversion sequences in class C25

The generating-function identity gives counts at degrees two and four. Wilf-equivalence
transports both counts to the second pattern set.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C25).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b101

open MetaMathlibExt PowerSeries

private abbrev B : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩, ⟨.lt, false, false⟩}

private abbrev C : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, false⟩}

private theorem counts : signedInvAvoidCount B 2 = 5 ∧ signedInvAvoidCount B 4 = 23 := by
  have hf := signedInvSeq_wilf_and_gf_b1b0_b0b0_0b1_01.2
  change ((1 - X) * (1 - 2 * X)) * signedInvAvoidGF B = 1 - X + X ^ 2 at hf
  have expand : ((1 - X) * (1 - 2 * X)) * signedInvAvoidGF B =
      signedInvAvoidGF B -
        (X * signedInvAvoidGF B + X * signedInvAvoidGF B + X * signedInvAvoidGF B) +
          (X * (X * signedInvAvoidGF B) + X * (X * signedInvAvoidGF B)) := by ring
  rw [expand] at hf
  have h2 := congrArg (coeff 2) hf
  have h3 := congrArg (coeff 3) hf
  have h4 := congrArg (coeff 4) hf
  norm_num only [map_add, map_sub, coeff_succ_X_mul, coeff_signedInvAvoidGF,
    signedInvAvoidCount_zero, signedInvAvoidCount_one, coeff_one, coeff_X, coeff_X_pow,
    ite_true, ite_false] at h2 h3 h4
  constructor
  · exact_mod_cast (by linarith : (signedInvAvoidCount B 2 : ℚ) = 5)
  · exact_mod_cast (by linarith : (signedInvAvoidCount B 4 : ℚ) = 23)

example : signedInvAvoidCount B 2 = 5 := counts.1

example : signedInvAvoidCount B 4 = 23 := counts.2

example : signedInvAvoidCount C 2 = 5 := by
  rw [← congrFun signedInvSeq_wilf_and_gf_b1b0_b0b0_0b1_01.1 2]
  exact counts.1

example : signedInvAvoidCount C 4 = 23 := by
  rw [← congrFun signedInvSeq_wilf_and_gf_b1b0_b0b0_0b1_01.1 4]
  exact counts.2

end SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b101
end MathlibExtTest.Combinatorics.Enumerative
