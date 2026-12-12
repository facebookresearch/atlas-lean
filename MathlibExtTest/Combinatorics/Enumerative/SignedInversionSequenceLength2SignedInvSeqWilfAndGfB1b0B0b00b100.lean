/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b100
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for signed inversion sequences in class C41

The generating-function identity gives thirteen length-three avoiders in the first class.
The Wilf-equivalence transports this count to the second class.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C41).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b100
open MetaMathlibExt PowerSeries
public section
private theorem degree_three :
    coeff 3 (signedInvAvoidGF {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
      ⟨.eq, false, false⟩}) = 13 := by
  have c1 (a : ℕ) : coeff 1 (a : ℚ⟦X⟧) = 0 := by
    rw [← map_natCast C, coeff_C]
    simp
  have c2 (a : ℕ) : coeff 2 (a : ℚ⟦X⟧) = 0 := by
    rw [← map_natCast C, coeff_C]
    simp
  have h0 (a : ℕ) : coeff 0 ((1 - (a : ℚ⟦X⟧) * X)⁻¹ : ℚ⟦X⟧) = 1 := by
    rw [coeff_inv]
    simp
  have h1 (a : ℕ) : coeff 1 ((1 - (a : ℚ⟦X⟧) * X)⁻¹ : ℚ⟦X⟧) = (a : ℚ) := by
    rw [coeff_inv]
    norm_num [Finset.antidiagonal, coeff_mul, coeff_X, h0, coeff_natCast_mul]
  have h2 (a : ℕ) : coeff 2 ((1 - (a : ℚ⟦X⟧) * X)⁻¹ : ℚ⟦X⟧) = (a : ℚ) ^ 2 := by
    rw [coeff_inv]
    norm_num [Finset.antidiagonal, coeff_mul, coeff_X, h0, h1, pow_two, c1, coeff_natCast_mul]
  have h3 (a : ℕ) : coeff 3 ((1 - (a : ℚ⟦X⟧) * X)⁻¹ : ℚ⟦X⟧) = (a : ℚ) ^ 3 := by
    rw [coeff_inv]
    norm_num [Finset.antidiagonal, coeff_mul, coeff_X, h0, h1, h2, pow_succ, c1, c2,
      coeff_natCast_mul]
    ring
  have g0 : coeff 0 ((1 - X)⁻¹ : ℚ⟦X⟧) = 1 := by simp [coeff_inv]
  have g1 : coeff 1 ((1 - X)⁻¹ : ℚ⟦X⟧) = 1 := by simpa using h1 1
  have g2 : coeff 2 ((1 - X)⁻¹ : ℚ⟦X⟧) = 1 := by simpa using h2 1
  have g3 : coeff 3 ((1 - X)⁻¹ : ℚ⟦X⟧) = 1 := by simpa using h3 1
  have h12 : coeff 1 ((1 - 2 * X)⁻¹ : ℚ⟦X⟧) = 2 := by simpa using h1 2
  have h22 : coeff 2 ((1 - 2 * X)⁻¹ : ℚ⟦X⟧) = 4 := by
    calc
      coeff 2 ((1 - 2 * X)⁻¹ : ℚ⟦X⟧) = (2 : ℚ) ^ 2 := by simpa using h2 2
      _ = 4 := by norm_num
  have h13 : coeff 1 ((1 - 3 * X)⁻¹ : ℚ⟦X⟧) = 3 := by simpa using h1 3
  rw [signedInvSeq_wilf_and_gf_b1b0_b0b0_0b1_00.2 3]
  have hi : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hi]
  norm_num [coeff_mul, coeff_X_pow_mul', coeff_X, Finset.antidiagonal,
    h12, h22, h13, g0, g1, g2, g3]
example : signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩,
    ⟨.lt, false, true⟩, ⟨.eq, false, false⟩} 3 = 13 := by
  have h := degree_three
  rw [coeff_signedInvAvoidGF] at h
  exact_mod_cast h
example : signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
    ⟨.eq, true, false⟩, ⟨.lt, false, false⟩} 3 = 13 := by
  have h := degree_three
  rw [coeff_signedInvAvoidGF, signedInvSeq_wilf_and_gf_b1b0_b0b0_0b1_00.1] at h
  exact_mod_cast h
end
end SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b100
end MathlibExtTest.Combinatorics.Enumerative
