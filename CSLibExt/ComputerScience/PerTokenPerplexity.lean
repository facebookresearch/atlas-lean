/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.InformationTheory.LogLoss
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Per-token perplexity on held-out text

This module scores every predicted token in a held-out text. It forms the
prefix–target sample with `Cslib.MachineLearning.InformationTheory.heldOutTokenSample`,
then returns base-two perplexity of the cross-entropy loss, or `none` when no
position is scored.

## Main results

* `Cslib.MachineLearning.InformationTheory.tokenStreamSample`: pairs of stream prefixes and targets.
* `Cslib.MachineLearning.InformationTheory.heldOutTokenSample`: the ordered
  sample for a stream or sentences.
* `Cslib.MachineLearning.InformationTheory.baseTwoPerplexity`: `2 ^ loss` with `2 ^ ∞ = ∞`.
* `Cslib.MachineLearning.InformationTheory.perTokenPerplexity`: the per-token
  score, or `none` when empty.
* `Cslib.MachineLearning.InformationTheory.perTokenPerplexity_spec`: length,
  empty, base-two, likelihood and zero-probability facts.

## References

* Michael Collins, *Language Modeling*, §§1.2.1–1.2.2 and 1.3.3.
* Daniel Jurafsky and James H. Martin, *Speech and Language Processing*,
  January 2026 draft, §3.3, equations (3.14)–(3.15).
-/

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

private theorem tokenStreamSample_length {V : Type*} (tokens : List V) :
    (tokenStreamSample tokens).length = tokens.length := by
  simp [tokenStreamSample]

private theorem heldOutTokenSample_length {V : Type*} (stop : V)
    (corpus : List V ⊕ List (List {token : V // token ≠ stop})) :
    (heldOutTokenSample stop corpus).length =
      (match corpus with
        | .inl tokens => tokens.length
        | .inr sentences => (sentences.map fun sentence => sentence.length + 1).sum) := by
  cases corpus with
  | inl tokens =>
    simp [heldOutTokenSample, tokenStreamSample_length]
  | inr sentences =>
    simp [heldOutTokenSample, List.length_flatMap, tokenStreamSample_length,
      List.length_append]

private theorem perTokenPerplexity_eq_none_iff {V : Type*} [Fintype V]
    (q : List V → PMF V) (stop : V)
    (corpus : List V ⊕ List (List {token : V // token ≠ stop})) :
    perTokenPerplexity q stop corpus = none ↔
      (heldOutTokenSample stop corpus).length = 0 := by
  have hPT : perTokenPerplexity q stop corpus =
      if (heldOutTokenSample stop corpus).length = 0 then none
      else some (baseTwoPerplexity
        (crossEntropyLoss q (heldOutTokenSample stop corpus).get)) := rfl
  rw [hPT]
  by_cases h : (heldOutTokenSample stop corpus).length = 0 <;> simp [h]

private theorem perTokenPerplexity_eq_some {V : Type*} [Fintype V]
    (q : List V → PMF V) (stop : V)
    (corpus : List V ⊕ List (List {token : V // token ≠ stop}))
    (hN : (heldOutTokenSample stop corpus).length ≠ 0) :
    perTokenPerplexity q stop corpus =
      some (baseTwoPerplexity
        (crossEntropyLoss q (heldOutTokenSample stop corpus).get)) := by
  have hPT : perTokenPerplexity q stop corpus =
      if (heldOutTokenSample stop corpus).length = 0 then none
      else some (baseTwoPerplexity
        (crossEntropyLoss q (heldOutTokenSample stop corpus).get)) := rfl
  rw [hPT]
  simp [hN]

private theorem baseTwoPerplexity_eq_top_iff (loss : ℝ≥0∞) :
    baseTwoPerplexity loss = ∞ ↔ loss = ∞ := by
  unfold baseTwoPerplexity
  by_cases h : loss = ∞
  · simp [h]
  · have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
    have h2netop : (2 : ℝ≥0∞) ≠ ∞ := by simp
    simp [h, ENNReal.rpow_eq_top_iff, h2ne0, h2netop]

private theorem baseTwoPerplexity_crossEntropyLoss_eq {V : Type*} [Fintype V] {N : ℕ}
    (q : List V → PMF V) (D : Fin N → List V × V) (hN : N ≠ 0)
    (hL : 0 < ∏ i, q (D i).1 (D i).2) :
    baseTwoPerplexity (crossEntropyLoss q D) =
      (∏ i, q (D i).1 (D i).2) ^ (-1 / (N : ℝ)) := by
  have hLne0 : (∏ i, q (D i).1 (D i).2) ≠ 0 := ne_of_gt hL
  have hpos : ∀ i, q (D i).1 (D i).2 ≠ 0 := by
    intro i hi
    have hL0 : (∏ i, q (D i).1 (D i).2) = 0 := by
      rw [Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ i, hi⟩
    exact hLne0 hL0
  have hHne : crossEntropyLoss q D ≠ ∞ := by
    intro htop
    rw [crossEntropyLoss_eq_top_iff q D hN] at htop
    obtain ⟨i, hi⟩ := htop
    exact hpos i hi
  have hLle1 : (∏ i, q (D i).1 (D i).2) ≤ 1 :=
    Finset.prod_le_one (fun i _ => PMF.coe_le_one _ _)
  have hLnetop : (∏ i, q (D i).1 (D i).2) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) hLle1
  have hLtoReal : (∏ i, q (D i).1 (D i).2).toReal =
      ∏ i, (q (D i).1 (D i).2).toReal := ENNReal.toReal_prod _ _
  have hLpos : 0 < (∏ i, q (D i).1 (D i).2).toReal :=
    ENNReal.toReal_pos hLne0 hLnetop
  have hH : crossEntropyLoss q D =
      ENNReal.ofReal (-Real.logb 2 (∏ i, (q (D i).1 (D i).2).toReal)) / N :=
    crossEntropyLoss_eq_neg_logb_prod q D hpos
  have hprod_nonneg : 0 ≤ ∏ i, (q (D i).1 (D i).2).toReal :=
    Finset.prod_nonneg (fun i _ => ENNReal.toReal_nonneg)
  have hprod_le1 : ∏ i, (q (D i).1 (D i).2).toReal ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => ENNReal.toReal_nonneg) fun i _ =>
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have hXnonneg : 0 ≤ -Real.logb 2 (∏ i, (q (D i).1 (D i).2).toReal) :=
    neg_nonneg.mpr (Real.logb_nonpos one_lt_two hprod_nonneg hprod_le1)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hHtoReal : (crossEntropyLoss q D).toReal =
      (-Real.logb 2 (∏ i, (q (D i).1 (D i).2).toReal)) / (N : ℝ) := by
    rw [hH, ENNReal.toReal_div, ENNReal.toReal_ofReal hXnonneg,
      ENNReal.toReal_natCast]
  have hHtoReal' : (crossEntropyLoss q D).toReal =
      (-Real.logb 2 (∏ i, q (D i).1 (D i).2).toReal) / (N : ℝ) := by
    rw [hHtoReal, ← hLtoReal]
  have hBT : baseTwoPerplexity (crossEntropyLoss q D) =
      (2 : ℝ≥0∞) ^ (crossEntropyLoss q D).toReal := by
    unfold baseTwoPerplexity
    simp [hHne]
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_natCast 2).symm
  have hLeq : (∏ i, q (D i).1 (D i).2) =
      ENNReal.ofReal (∏ i, q (D i).1 (D i).2).toReal :=
    (ENNReal.ofReal_toReal hLnetop).symm
  rw [hBT, h2eq, hLeq,
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_rpow_of_pos hLpos]
  congr 1
  rw [hHtoReal']
  have heq : (-Real.logb 2 (∏ i, q (D i).1 (D i).2).toReal) / (N : ℝ) =
      (Real.logb 2 (∏ i, q (D i).1 (D i).2).toReal) * (-1 / (N : ℝ)) := by ring
  rw [heq, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hLpos]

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
public theorem perTokenPerplexity_spec {V : Type*} [Fintype V] [Nonempty V]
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
        ∃ i : Fin N, q (D.get i).1 (D.get i).2 = 0)) := by
  refine ⟨heldOutTokenSample_length stop corpus,
    perTokenPerplexity_eq_none_iff q stop corpus, ?_⟩
  intro hN
  have hPTsome : perTokenPerplexity q stop corpus =
      some (baseTwoPerplexity
        (crossEntropyLoss q (heldOutTokenSample stop corpus).get)) :=
    perTokenPerplexity_eq_some q stop corpus hN
  have hInf : perTokenPerplexity q stop corpus = some ∞ ↔
      crossEntropyLoss q (heldOutTokenSample stop corpus).get = ∞ := by
    rw [hPTsome]
    simp [baseTwoPerplexity_eq_top_iff]
  refine ⟨hPTsome, hInf, ?_, ?_⟩
  · intro hL
    rw [hPTsome]
    congr 1
    exact baseTwoPerplexity_crossEntropyLoss_eq q
      (heldOutTokenSample stop corpus).get hN hL
  · rw [hInf, crossEntropyLoss_eq_top_iff q (heldOutTokenSample stop corpus).get hN]

end Cslib.MachineLearning.InformationTheory
