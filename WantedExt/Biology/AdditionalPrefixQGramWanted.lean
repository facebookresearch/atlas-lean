/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Filtering.QGramLemma
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace WantedExt.Biology.AdditionalPrefixQGramWanted

open Cslib.Bioinformatics.Filtering.QGramLemma

/-- The two-of-`(k + 2)` non-overlapping `q`-gram filter. The read is `x`, and `window p`
is the aligned reference word at candidate start position `p`. The selected offsets `s`
index occurrences, so repeated `q`-gram strings remain separate selections. The normalized
inverted list `L i` contains exactly the candidates with an aligned match at offset `i`.

Every candidate within Hamming distance `k` belongs to at least two selected lists.
The intersection of the ordinary prefix filters over all `k + 1` element subfamilies equals
the union of pairwise list intersections, which is contained in every such prefix filter.
The empty `q`-gram case `q = 0` is allowed, as in the prerequisite.

Source: J. Kim, C. Li and X. Xie, "Improving read mapping using additional prefix grams",
BMC Bioinformatics 15:42 (2014), Lemma 1 and the candidate generation section,
https://doi.org/10.1186/1471-2105-15-42. -/
public theorem_wanted two_of_additional_prefix_qgram {α γ : Type*} [DecidableEq α]
    {w q k : ℕ} (x : Fin w → α) (window : γ → Fin w → α)
    (s : Finset (Fin (w + 1 - q))) (L : Fin (w + 1 - q) → Set γ)
    (hs : s.card = k + 2)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (i : ℕ) + q ≤ j ∨ (j : ℕ) + q ≤ i)
    (hL : ∀ i ∈ s, ∀ p, p ∈ L i ↔ qGram x q i = qGram (window p) q i) :
    let prefixCandidates (t : Finset (Fin (w + 1 - q))) : Set γ :=
      {p | ∃ i ∈ t, p ∈ L i}
    let twoHitCandidates : Set γ :=
      {p | ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ p ∈ L i ∧ p ∈ L j}
    ({p | hammingDist x (window p) ≤ k} ⊆ twoHitCandidates) ∧
      ({p | ∀ t ∈ s.powersetCard (k + 1), p ∈ prefixCandidates t} = twoHitCandidates) ∧
      (∀ t ∈ s.powersetCard (k + 1), twoHitCandidates ⊆ prefixCandidates t)

end WantedExt.Biology.AdditionalPrefixQGramWanted
