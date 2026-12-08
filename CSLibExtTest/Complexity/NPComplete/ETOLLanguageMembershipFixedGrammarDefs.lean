/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammarDefs

namespace MetaMathlibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (G : TOLGrammar) (w : List ℕ) :
    membershipDec G (bitEncode w) = true ↔
      w ∈ language G := by
  simp [membershipDec, bitDecode_bitEncode]

/-- The grammar with one symbol `0`, start `0`, and one table rewriting `0` to `0`. -/
private abbrev G1 : TOLGrammar := (1, [[(0, [0])]], 0)

/-- `G1` is well formed and `ε`-free. -/
example : WellFormed G1 ∧ EpsilonFree G1 :=
  ⟨⟨by decide, by decide, fun t ht a ha => ⟨[0], by
    simp at ht; subst ht; obtain rfl : a = 0 := by omega
    simp⟩⟩, by unfold EpsilonFree; decide⟩

/-- Every string derivable in `G1` is `0`: the one production keeps it. -/
private theorem G1_derives {w : List ℕ} (h : w ∈ language G1) : w = [0] := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    obtain ⟨t, ht, ws, hws, rfl⟩ := hstep
    simp only [List.mem_singleton] at ht
    subst ht
    obtain ⟨w, ws', hw, hrest, rfl⟩ := List.forall₂_cons_left_iff.1 hws
    rw [List.forall₂_nil_left_iff] at hrest
    subst hrest
    simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hw
    subst hw
    rfl

/-- The decision problem for `G1` accepts the start string `0`. -/
example : membershipDec G1 (bitEncode [0]) = true :=
  (dec_bitEncode _ _).2 Relation.ReflTransGen.refl

/-- It rejects the empty string, which `G1` never derives. -/
example : membershipDec G1 (bitEncode ([] : List ℕ)) = false := by
  have h : [] ∉ language G1 := fun h => absurd (G1_derives h) (by simp)
  simp [membershipDec, bitDecode_bitEncode, h]

/-- It rejects the string `00`, which `G1` never derives either. -/
example : membershipDec G1 (bitEncode [0, 0]) = false := by
  have h : [0, 0] ∉ language G1 := fun h => absurd (G1_derives h) (by simp)
  simp [membershipDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding. -/
example (G : TOLGrammar) : membershipDec G [true] = false := by
  have h : bitDecode (α := List ℕ) [true] = none := rfl
  simp [membershipDec, h]

end MetaMathlibExt.Complexity.NPComplete.ETOLLanguageMembershipFixedGrammar
