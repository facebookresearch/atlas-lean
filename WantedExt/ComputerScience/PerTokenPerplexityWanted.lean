/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.InformationTheory.LogLoss
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

namespace Cslib.MachineLearning.InformationTheory

open scoped ENNReal BigOperators

/-- Every token paired with its preceding stream prefix, starting with the empty prefix. -/
def tokenStreamSample {V : Type*} (tokens : List V) : List (List V × V) :=
  List.ofFn fun i : Fin tokens.length => (tokens.take i.val, tokens.get i)

/-- Return the ordered pairs of preceding prefix and target token. For a stream, pair every token
with its stream prefix and append nothing. For a list of sentences whose tokens exclude the stop
symbol, append one stop to each sentence, form the pairs starting from an empty prefix each time,
and concatenate the lists in sentence order. -/
def heldOutTokenSample {V : Type*} (stop : V)
    (corpus : List V ⊕ List (List {token : V // token ≠ stop})) : List (List V × V) :=
  match corpus with
  | .inl tokens => tokenStreamSample tokens
  | .inr sentences => sentences.flatMap fun sentence =>
      tokenStreamSample (sentence.map Subtype.val ++ [stop])

/-- Base-two exponentiation of a loss in bits, extended by `2^∞ = ∞`. -/
noncomputable def baseTwoPerplexity (loss : ℝ≥0∞) : ℝ≥0∞ :=
  if loss = ∞ then ∞ else (2 : ℝ≥0∞) ^ loss.toReal

/-- Form the prefix–target sample with `heldOutTokenSample`. Return `none` if it is empty. Otherwise
return `some (2^H)`, where `H` is the model's cross-entropy loss in bits on that sample and
`2^∞ = ∞`. -/
noncomputable def perTokenPerplexity {V : Type*} [Fintype V]
    (q : List V → PMF V) (stop : V)
    (corpus : List V ⊕ List (List {token : V // token ≠ stop})) : Option ℝ≥0∞ :=
  let D := heldOutTokenSample stop corpus
  if D.length = 0 then none else some (baseTwoPerplexity (crossEntropyLoss q D.get))

/-- **Per-token perplexity on held-out text.** Fix a tokenizer, a finite nonempty vocabulary,
then a next-token model `q`, before the tokenized corpus. For a nonempty stream, score every
ordinary position after its actual prefix, including the first token after the empty prefix,
and append no stop. For a nonempty list of complete sentences, ordinary tokens exclude `stop`;
append exactly one stop per sentence and reset the prefix at each sentence boundary. The
normalization is the stream length or the sum of stop-inclusive sentence lengths. A start
marker supplied only as context is part of `q` and adds no scored position.

The score is `2^H`, where `H` is the prerequisite cross-entropy loss in bits, and infinite loss
has infinite score. Positive corpus likelihood `L` gives `L^(-1/N)`; a scored token with zero
probability gives infinite score. A corpus with zero scored positions has no per-token score.

Sources: Michael Collins, *Language Modeling*, §§1.2.1–1.2.2 and 1.3.3;
Daniel Jurafsky and James H. Martin, *Speech and Language Processing*, January 2026 draft,
§3.3, equations (3.14)–(3.15). -/
theorem_wanted perTokenPerplexity_spec {V : Type*} [Fintype V] [Nonempty V]
    (q : List V → PMF V) (stop : V)
    (corpus : List V ⊕ List (List {token : V // token ≠ stop})) :
    let D := heldOutTokenSample stop corpus
    let N := D.length
    let H := crossEntropyLoss q D.get
    let L := ∏ i : Fin N, q (D.get i).1 (D.get i).2
    N = (match corpus with
      | .inl tokens => tokens.length
      | .inr sentences => (sentences.map fun sentence => sentence.length + 1).sum) ∧
    (perTokenPerplexity q stop corpus = none ↔ N = 0) ∧
    (N ≠ 0 →
      perTokenPerplexity q stop corpus = some (baseTwoPerplexity H) ∧
      (perTokenPerplexity q stop corpus = some ∞ ↔ H = ∞) ∧
      (0 < L → perTokenPerplexity q stop corpus = some (L ^ (-1 / (N : ℝ)))) ∧
      (perTokenPerplexity q stop corpus = some ∞ ↔
        ∃ i : Fin N, q (D.get i).1 (D.get i).2 = 0))

end Cslib.MachineLearning.InformationTheory
