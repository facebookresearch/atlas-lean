/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs

/-!
# Word alignment of a subtoken sequence
-/

namespace Cslib.MachineLearning.Tokenization

/-- **Word alignment of a subtoken sequence.** The function `u` describes the whole,
untruncated tokenization: `i : Fin m` denotes position `i.val + 1`. Its identities are
pairs of a sequence index (zero or one) and a zero-based local word index; `none` denotes
special or padding positions. The scored input word occurrences have identities
`inputWords`; `inputToGold` is their bijection with the scored gold word occurrences,
indexed in reading order by `Fin n`. The identity `a k` belongs to gold occurrence `k`,
and `hcorrespondence` verifies the occurrence correspondence. Word text is not an identity.
There is at least one scored word, and the identities `a` are distinct and never absent.

Assume each scored identity occurs and every token of a word precedes every token of the
next scored word. Construct the complete blocks `B` and first-subtoken positions `f`.
Block membership is exactly equality with the scored identity, every block is nonempty,
adjacent blocks satisfy `max B k < min B (k + 1)`, and `f k` is the block minimum.
A position belongs to the union of the blocks exactly when it has a scored word identity.
This includes every continuation piece of each scored word.

Sources: Hugging Face Transformers v4.46.0, *Tokenizer reference*, `BatchEncoding.word_ids`,
`sequence_ids`, `word_to_tokens`, `is_split_into_words`, and `pad_token`,
https://huggingface.co/docs/transformers/v4.46.0/en/main_classes/tokenizer;
J. Devlin et al., *BERT: Pre-training of Deep Bidirectional Transformers for Language
Understanding*, §3, “Input/Output Representations”, and Figure 2,
https://aclanthology.org/N19-1423.pdf. -/
public def_wanted wordAlignment {m n : ℕ} (hn : 1 ≤ n)
    (u : Fin m → Option (Fin 2 × ℕ)) (inputWords a : Fin n → Fin 2 × ℕ)
    (inputToGold : Fin n ≃ Fin n)
    (hcorrespondence : ∀ k, inputWords k = a (inputToGold k))
    (ha : Function.Injective a)
    (h_nonempty : ∀ k, ∃ i, u i = some (a k))
    (h_order : ∀ (k l : Fin n), k.val + 1 = l.val →
      ∀ (i j : Fin m), u i = some (a k) → u j = some (a l) → i < j) :
    {alignment : (Fin n → Finset (Fin m)) × (Fin n → Fin m) //
      (∀ k i, i ∈ alignment.1 k ↔ u i = some (a k)) ∧
      ∃ hB : ∀ k, (alignment.1 k).Nonempty,
        (∀ (k l : Fin n), k.val + 1 = l.val →
          (alignment.1 k).max' (hB k) < (alignment.1 l).min' (hB l)) ∧
        (∀ k, alignment.2 k = (alignment.1 k).min' (hB k)) ∧
        (∀ i, (∃ k, i ∈ alignment.1 k) ↔ ∃ k, u i = some (a k))}

end Cslib.MachineLearning.Tokenization
