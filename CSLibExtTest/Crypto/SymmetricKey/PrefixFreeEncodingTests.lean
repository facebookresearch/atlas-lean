/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.PrefixFreeEncoding

/-!
# Tests for bounded prefix-free encodings

The examples compute the properties of concrete lists directly and use the public
characterization without unfolding the predicates. They also check a count header on
empty and one-block inputs.
-/

namespace Cslib.Crypto.SymmetricKey

private def mixedLengthCode : Bool → List Bool
  | false => [false]
  | true => [true, false]

-- The words have different first blocks and the longer one meets the bound exactly.
example : IsBoundedPrefixFreeEncoding 2 mixedLengthCode := by
  refine isBoundedPrefixFreeEncoding_iff.mpr ⟨?_, ?_, ?_⟩
  · intro a b h
    cases a <;> cases b <;> simp_all [mixedLengthCode]
  · intro a b h
    cases a <;> cases b <;> simp_all [mixedLengthCode]
  · intro b
    cases b <;> decide

-- Lowering only the bound rejects the length-two word.
example : ¬ IsBoundedPrefixFreeEncoding 1 mixedLengthCode := by
  intro h
  have hlength := (isBoundedPrefixFreeEncoding_iff.mp h).2.2 true
  exact (by decide : ¬ (mixedLengthCode true).length ≤ 1) hlength

-- The image is a singleton but the encoder is not injective.
example : ¬ IsBoundedPrefixFreeEncoding 1 (fun _ : Bool => [false]) := by
  intro h
  have hinj := (isBoundedPrefixFreeEncoding_iff.mp h).1
  exact Bool.false_ne_true (@hinj false true rfl)

-- The words [] and [true] are distinct and bounded, but [] is a proper prefix.
example : ¬ IsBoundedPrefixFreeEncoding 1 (fun b : Bool => if b then [true] else []) := by
  intro h
  have hprefix := (isBoundedPrefixFreeEncoding_iff.mp h).2.1
  exact (by decide : ([] : List Bool) ≠ [true]) (@hprefix false true List.nil_prefix)

-- At bound zero, the sole message can be encoded by the empty list even over an empty alphabet.
example : IsBoundedPrefixFreeEncoding 0 (fun _ : Unit => ([] : List Empty)) := by
  refine isBoundedPrefixFreeEncoding_iff.mpr ⟨?_, ?_, ?_⟩
  · intro a b _
    exact Subsingleton.elim a b
  · intro _ _ _
    rfl
  · intro _
    decide

private def countCode (xs : {xs : List (Fin 2) // xs.length ≤ 1}) : List (Fin 2) :=
  ⟨xs.val.length, Nat.lt_succ_of_le xs.property⟩ :: xs.val

-- Hand-computed codewords: the empty payload gets [0], while [0] and [1] get [1, 0] and [1, 1].
example : countCode ⟨[], by decide⟩ = [0] := by decide
example : countCode ⟨[0], by decide⟩ = [1, 0] := by decide
example : countCode ⟨[1], by decide⟩ = [1, 1] := by decide

-- In particular the empty payload adds a block, and the one-block payload needs two blocks.
example : (countCode ⟨[], by decide⟩).length = 1 ∧
    (countCode ⟨[0], by decide⟩).length = 2 := by decide

example : ¬ countCode ⟨[], by decide⟩ <+: countCode ⟨[0], by decide⟩ := by decide
example : ¬ countCode ⟨[0], by decide⟩ <+: countCode ⟨[], by decide⟩ := by decide
example : ¬ countCode ⟨[0], by decide⟩ <+: countCode ⟨[1], by decide⟩ := by decide

-- A client can use the general construction with the identity count representation.
example : IsBoundedPrefixFreeEncoding 2 countCode :=
  isBoundedPrefixFreeEncoding_prepend_block_count (Function.Embedding.refl (Fin 2))

end Cslib.Crypto.SymmetricKey
