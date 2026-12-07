/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B0101

/-!
# Tests for signed inversion sequences in class C15

The generating-function identity gives the length-four count, and all six Wilf-equivalences
transfer that count to the other pattern sets.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C15).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B0101

open MetaMathlibExt PowerSeries

private abbrev B1 : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, false⟩}

private abbrev B2 : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩, ⟨.eq, false, false⟩}

private abbrev B3 : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}

private abbrev B4 : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, false, true⟩, ⟨.eq, false, false⟩}

private abbrev B5 : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩, ⟨.lt, false, false⟩}

private abbrev B6 : Finset SignedPattern2 :=
  {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}

private abbrev B7 : Finset SignedPattern2 :=
  {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.eq, false, true⟩, ⟨.eq, false, false⟩}

private theorem firstCount : signedInvAvoidCount B1 4 = 16 := by
  have hgf := signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01.2.2.2.2.2.2
  change (1 - 2 * X) * signedInvAvoidGF B1 = 1 at hgf
  rw [two_mul, sub_mul, one_mul, add_mul] at hgf
  have hr (n : ℕ) :
      (signedInvAvoidCount B1 (n + 1) : ℚ) =
        signedInvAvoidCount B1 n + signedInvAvoidCount B1 n := by
    have h := congrArg (coeff (n + 1)) hgf
    simp only [map_sub, map_add, coeff_succ_X_mul, coeff_signedInvAvoidGF, coeff_one,
      Nat.add_one_ne_zero, ite_false] at h
    exact sub_eq_zero.mp h
  have h4 : (signedInvAvoidCount B1 4 : ℚ) = 16 := by
    rw [hr 3, hr 2, hr 1, signedInvAvoidCount_one]
    norm_num
  exact_mod_cast h4

example :
    signedInvAvoidCount B1 4 = 16 ∧
    signedInvAvoidCount B2 4 = 16 ∧
    signedInvAvoidCount B3 4 = 16 ∧
    signedInvAvoidCount B4 4 = 16 ∧
    signedInvAvoidCount B5 4 = 16 ∧
    signedInvAvoidCount B6 4 = 16 ∧
    signedInvAvoidCount B7 4 = 16 := by
  have h := signedInvSeq_wilf_and_gf_b0b1_b0b0_b01_01
  have h12 := congrArg (fun f : ℕ → ℕ => f 4) h.1
  have h23 := congrArg (fun f : ℕ → ℕ => f 4) h.2.1
  have h34 := congrArg (fun f : ℕ → ℕ => f 4) h.2.2.1
  have h45 := congrArg (fun f : ℕ → ℕ => f 4) h.2.2.2.1
  have h56 := congrArg (fun f : ℕ → ℕ => f 4) h.2.2.2.2.1
  have h67 := congrArg (fun f : ℕ → ℕ => f 4) h.2.2.2.2.2.1
  change signedInvAvoidCount B1 4 = signedInvAvoidCount B2 4 at h12
  change signedInvAvoidCount B2 4 = signedInvAvoidCount B3 4 at h23
  change signedInvAvoidCount B3 4 = signedInvAvoidCount B4 4 at h34
  change signedInvAvoidCount B4 4 = signedInvAvoidCount B5 4 at h45
  change signedInvAvoidCount B5 4 = signedInvAvoidCount B6 4 at h56
  change signedInvAvoidCount B6 4 = signedInvAvoidCount B7 4 at h67
  have h2 := h12.symm.trans firstCount
  have h3 := h23.symm.trans h2
  have h4 := h34.symm.trans h3
  have h5 := h45.symm.trans h4
  have h6 := h56.symm.trans h5
  exact ⟨firstCount, h2, h3, h4, h5, h6, h67.symm.trans h6⟩

end MathlibExtTest.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B0101
