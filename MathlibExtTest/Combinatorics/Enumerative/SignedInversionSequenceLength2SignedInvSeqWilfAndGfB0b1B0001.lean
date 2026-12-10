/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0001
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for the three-pattern signed inversion sequence identity

The generating-function equation gives thirteen avoiders of length three for the first
pattern set. The counting-function equality gives the same count for the second set.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Lemma 1.
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0001

open MetaMathlibExt PowerSeries

private abbrev firstPatterns : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, false⟩}

private abbrev secondPatterns : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, false⟩}

example : signedInvAvoidCount firstPatterns 3 = 13 ∧
    signedInvAvoidCount secondPatterns 3 = 13 := by
  obtain ⟨hc, hgf⟩ := signedInvSeq_wilf_and_gf_b0b1_b00_01
  change signedInvAvoidCount firstPatterns = signedInvAvoidCount secondPatterns at hc
  let F := signedInvAvoidGF firstPatterns
  have h : F - (X * F + X * F + X * F) + X * (X * F) = 1 - X := by
    calc
      _ = (1 - 3 * X + X ^ 2) * F := by ring
      _ = _ := hgf
  have h₂ := congrArg (coeff (R := ℚ) 2) h
  norm_num only [map_add, map_sub, coeff_succ_X_mul, coeff_zero_X_mul, F,
    coeff_signedInvAvoidGF, signedInvAvoidCount_zero, signedInvAvoidCount_one,
    coeff_one, coeff_X] at h₂
  have count_two : signedInvAvoidCount firstPatterns 2 = 5 := by
    have hq : (signedInvAvoidCount firstPatterns 2 : ℚ) = 5 := by linarith
    exact_mod_cast hq
  have h₃ := congrArg (coeff (R := ℚ) 3) h
  norm_num only [map_add, map_sub, coeff_succ_X_mul, F, coeff_signedInvAvoidGF,
    signedInvAvoidCount_one, count_two, coeff_one, coeff_X] at h₃
  have count_three : signedInvAvoidCount firstPatterns 3 = 13 := by
    have hq : (signedInvAvoidCount firstPatterns 3 : ℚ) = 13 := by linarith
    exact_mod_cast hq
  exact ⟨count_three, (congrFun hc 3).symm.trans count_three⟩

end SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0001

end MathlibExtTest.Combinatorics.Enumerative
