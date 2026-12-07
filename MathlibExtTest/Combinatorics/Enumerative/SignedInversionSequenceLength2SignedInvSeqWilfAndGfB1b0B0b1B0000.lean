/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0000

/-!
# Tests for signed inversion sequences in class C46

We enumerate the first class at length three and transfer its count through both
Wilf-equivalences. We also derive the degree-three coefficient of the finite expression.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C46).
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0000

open MetaMathlibExt PowerSeries

private abbrev firstPatterns : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.eq, false, false⟩}

private abbrev BoundedWords := (i : Fin 3) → Fin (i.val + 1) × Bool

private def asWord (e : BoundedWords) : Fin 3 → ℕ × Bool :=
  fun i => ((e i).1.val, (e i).2)

private def Avoids (e : BoundedWords) : Prop :=
  ∀ p ∈ firstPatterns, ¬ SignedInvSeqContains (asWord e) p

private instance : DecidablePred Avoids := fun e => by
  unfold Avoids SignedInvSeqContains
  infer_instance

private theorem first_count_three : signedInvAvoidCount firstPatterns 3 = 14 := by
  let f : {e : Fin 3 → ℕ × Bool // (∀ i, (e i).1 ≤ i.val) ∧
      ∀ p ∈ firstPatterns, ¬ SignedInvSeqContains e p} ≃ {e : BoundedWords // Avoids e} :=
    { toFun := fun e => ⟨fun i =>
        (⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩, (e.val i).2), e.property.2⟩
      invFun := fun e => ⟨asWord e.val, fun i => Nat.le_of_lt_succ (e.val i).1.isLt,
        e.property⟩
      left_inv := fun e => Subtype.ext (funext fun _ => Prod.ext rfl rfl)
      right_inv := fun e => Subtype.ext (funext fun _ => Prod.ext (Fin.ext rfl) rfl) }
  rw [signedInvAvoidCount, Nat.card_congr f, Nat.card_eq_fintype_card]
  decide

example : signedInvAvoidCount
    {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, false, true⟩, ⟨.eq, false, false⟩} 3 = 14 := by
  rw [← congrFun signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_00.1 3]
  exact first_count_three

example : signedInvAvoidCount
    {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, false, true⟩, ⟨.eq, false, false⟩} 3 = 14 := by
  rw [← congrFun signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_00.2.1 3,
    ← congrFun signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_00.1 3]
  exact first_count_three

example : coeff 3 ((1 - X)⁻¹ + (1 - X)⁻¹ *
    ∑ j ∈ Finset.Icc (1 : ℕ) 3, X ^ j * (1 - (j : ℚ⟦X⟧) * X) *
      ∏ i ∈ Finset.Icc 1 (j + 1), (1 - (i : ℚ⟦X⟧) * X)⁻¹) = 14 := by
  rw [← signedInvSeq_wilf_and_gf_b1b0_b0b1_b00_00.2.2 3, coeff_signedInvAvoidGF]
  exact_mod_cast first_count_three

end SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0000
end MathlibExtTest.Combinatorics.Enumerative
