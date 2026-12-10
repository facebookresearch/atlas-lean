/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b10b100
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for signed inversion sequences in class C60

The coefficient formula gives five avoiders of length two and fifteen of length three;
the counting-function equality transfers the length-two count to the second forbidden set.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C60).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b10b100

open MetaMathlibExt PowerSeries

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, b⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}

private theorem geometric (a : ℕ) :
    (1 - (a : ℚ⟦X⟧) * X)⁻¹ = mk (fun n => (a : ℚ) ^ n) := by
  apply (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr
  have h := congrArg (rescale (a : ℚ)) (mk_one_mul_one_sub_eq_one ℚ)
  simpa [rescale_mk, rescale_X] using h

example : signedInvAvoidCount (patterns true) 2 = 5 ∧
    signedInvAvoidCount (patterns false) 2 = 5 := by
  obtain ⟨hc, hgf⟩ := signedInvSeq_wilf_and_gf_b1b0_b0b1_0b1_00
  change signedInvAvoidCount (patterns true) = signedInvAvoidCount (patterns false) at hc
  have h := hgf 2
  norm_num [Finset.sum_range_succ, Finset.prod_Icc_succ_top, geometric, map_add,
    coeff_X_pow_mul, coeff_X, coeff_X_pow, coeff_mul, Finset.antidiagonal, coeff_mk,
    coeff_signedInvAvoidGF] at h
  rw [← hc, and_self]
  exact_mod_cast h

example : signedInvAvoidCount (patterns true) 3 = 15 := by
  have h := signedInvSeq_wilf_and_gf_b1b0_b0b1_0b1_00.2 3
  norm_num [Finset.sum_range_succ, Finset.prod_Icc_succ_top, geometric, map_add,
    coeff_X_pow_mul, coeff_X, coeff_X_pow, coeff_mul, Finset.antidiagonal, coeff_mk,
    coeff_signedInvAvoidGF] at h
  exact_mod_cast h

end SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b10b100
end MathlibExtTest.Combinatorics.Enumerative
