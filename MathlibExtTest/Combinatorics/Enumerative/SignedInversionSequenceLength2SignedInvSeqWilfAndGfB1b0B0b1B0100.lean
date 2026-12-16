/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0100

/-!
# Tests for signed inversion sequences in class C23

The generating-function identity determines the count at length three; Wilf-equivalence
transfers it to the second avoidance class.

Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C23).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0100

open MetaMathlibExt PowerSeries

private abbrev B : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, false⟩}

private abbrev C : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩, ⟨.lt, false, false⟩}

private theorem count_three : signedInvAvoidCount B 3 = 10 := by
  let F := signedInvAvoidGF B
  have h := signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_00.2
  change (1 - X) ^ 3 * F = 1 - X + 2 * X ^ 2 at h
  have expand : (1 - X) ^ 3 * F =
      F - (X * F + X * F + X * F) +
        (X * (X * F) + X * (X * F) + X * (X * F)) - X * (X * (X * F)) := by
    ring
  rw [expand] at h
  have h2 := congrArg (coeff 2) h
  have h3 := congrArg (coeff 3) h
  norm_num [F, signedInvAvoidGF, coeff_succ_X_mul, coeff_zero_X_mul,
    signedInvAvoidCount_zero, signedInvAvoidCount_one, coeff_X] at h2 h3
  have hc : (signedInvAvoidCount B 3 : ℚ) = 10 := by linarith
  exact_mod_cast hc

example : signedInvAvoidCount B 3 = 10 := count_three

example : signedInvAvoidCount C 3 = 10 := by
  have h := congrFun signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_00.1 3
  exact h.symm.trans count_three

end SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0100
end MathlibExtTest.Combinatorics.Enumerative
