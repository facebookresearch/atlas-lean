/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b00b101

/-!
# Tests for signed inversion sequences in class C12

We extract the length-two and length-three counts from the generating-function identity
and transport them across both Wilf-equivalences. Concrete words distinguish the three
avoidance families.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C12).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b00b101

public section

open MetaMathlibExt PowerSeries

private abbrev first : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩, ⟨.lt, false, false⟩}

private abbrev second : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}

private abbrev third : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, true⟩, ⟨.eq, false, false⟩}

example :
    signedInvAvoidCount first 2 = 4 ∧ signedInvAvoidCount second 2 = 4 ∧
    signedInvAvoidCount third 2 = 4 ∧ signedInvAvoidCount first 3 = 6 ∧
    signedInvAvoidCount second 3 = 6 ∧ signedInvAvoidCount third 3 = 6 := by
  obtain ⟨h₁₂, h₂₃, hgf⟩ := signedInvSeq_wilf_and_gf_b0b1_b0b0_0b1_01
  change signedInvAvoidCount first = signedInvAvoidCount second at h₁₂
  change signedInvAvoidCount second = signedInvAvoidCount third at h₂₃
  let F := signedInvAvoidGF first
  have h : F - (X * F + X * F) + X * (X * F) = 1 + X * X := by
    calc
      _ = ((1 - X) ^ 2) * F := by ring
      _ = _ := by simpa only [pow_two] using hgf
  have h₂ := congrArg (coeff (R := ℚ) 2) h
  norm_num [coeff_succ_X_mul, F, coeff_signedInvAvoidGF, signedInvAvoidCount_zero,
    signedInvAvoidCount_one, coeff_one, coeff_X] at h₂
  have hc₂ : signedInvAvoidCount first 2 = 4 := by
    exact_mod_cast (show (signedInvAvoidCount first 2 : ℚ) = 4 by linarith)
  have h₃ := congrArg (coeff (R := ℚ) 3) h
  norm_num [coeff_succ_X_mul, F, coeff_signedInvAvoidGF, hc₂, signedInvAvoidCount_one,
    coeff_one, coeff_X] at h₃
  have hc₃ : signedInvAvoidCount first 3 = 6 := by
    exact_mod_cast (show (signedInvAvoidCount first 3 : ℚ) = 6 by linarith)
  simp only [← h₂₃, ← h₁₂, hc₂, hc₃, and_self]

example :
    (∀ i : Fin 3, (![(0, false), (0, true), (0, false)] i).1 ≤ i) ∧
    (∀ p ∈ first, ¬ SignedInvSeqContains ![(0, false), (0, true), (0, false)] p) ∧
    SignedInvSeqContains ![(0, false), (0, true), (0, false)] ⟨.eq, false, false⟩ := by
  simp only [first, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp]
  unfold SignedInvSeqContains
  decide

example :
    (∀ i : Fin 3, (![(0, false), (1, false), (0, true)] i).1 ≤ i) ∧
    (∀ p ∈ second, ¬ SignedInvSeqContains ![(0, false), (1, false), (0, true)] p) ∧
    SignedInvSeqContains ![(0, false), (1, false), (0, true)] ⟨.lt, false, false⟩ ∧
    SignedInvSeqContains ![(0, false), (1, false), (0, true)] ⟨.eq, false, true⟩ := by
  simp only [second, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp]
  unfold SignedInvSeqContains
  decide

example :
    (∀ i : Fin 3, (![(0, false), (1, true), (1, false)] i).1 ≤ i) ∧
    (∀ p ∈ third, ¬ SignedInvSeqContains ![(0, false), (1, true), (1, false)] p) ∧
    SignedInvSeqContains ![(0, false), (1, true), (1, false)] ⟨.lt, false, true⟩ := by
  simp only [third, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp]
  unfold SignedInvSeqContains
  decide

end

end SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b00b101
end MathlibExtTest.Combinatorics.Enumerative
