/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixTree
public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords
public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords.Extraction
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Set.Card

/-! # Irredundant common subwords and matching statistics -/

@[expose] public section

namespace WantedExt.Biology.IrredundantCommonSubwordsWanted

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.StringMatching (occurrences)
open Domains.Biology.ComputationalBiology.IrredundantCommonSubwords

/-- **Irredundant common subwords, matching statistics and their linear-time extraction.** For
lists `s₁` and `s₂`, with positions counted from `0`: the matching statistics of `s₁` against
`s₂` are the superimposed scores of the irredundant common subwords
(`matchingStatistic_eq_superimposedScore`); a common subword with an occurrence in `s₁` that is
not covered by other common subwords is irredundant and cannot be omitted
(`superimposedScore_erase_lt_matchingStatistic`); and there are at most
`s₁.length + s₂.length` irredundant common subwords (`card_irredundantSubwords_le`).

A compact generalized suffix tree of `s₁` and `s₂` exists, and on any such tree the specified
extraction machine halts in phase `8` within `32 * (s₁.length + s₂.length + 1)` bounded
instruction blocks, using at most `64 * (s₁.length + s₂.length + 1)` live RAM cells (as
`extractionSpace` counts them) at every intermediate state. It outputs distinct node IDs of the
tree whose words are pairwise distinct and are exactly the irredundant common subwords. Each
block has a fixed number of instructions in the word-RAM model, with words of logarithmic size.
Output consists of unique node descriptors; materializing all decoded word lists is outside the
bound. Tree construction is outside extraction, in particular the imported naive
`SuffixTree.suffixTree` constructor.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012), 34, Definition 1, Proposition 1 and
"Discovery of the irredundant common subwords", https://doi.org/10.1186/1748-7188-7-34. -/
public theorem_wanted matchingStatistics_eq_superposition_and_linear_extraction
    {α : Type*} [DecidableEq α] (s₁ s₂ : List α) :
    (∀ i : ℕ, matchingStatistic s₁ s₂ i =
      superimposedScore s₁ (irredundantSubwords s₁ s₂) i) ∧
    (∀ (w : List α) (k : ℕ), IsCommonSubword s₁ s₂ w → k ∈ occurrences w s₁ →
      ¬ IsCovered s₁ s₂ s₁ w k →
      w ∈ irredundantSubwords s₁ s₂ ∧
        superimposedScore s₁ ((irredundantSubwords s₁ s₂).erase w) k <
          matchingStatistic s₁ s₂ k) ∧
    (irredundantSubwords s₁ s₂).card ≤ s₁.length + s₂.length ∧
    (∃ t : Array TreeNode, GeneralizedSuffixTree s₁ s₂ t) ∧
    (∀ t : Array TreeNode, GeneralizedSuffixTree s₁ s₂ t →
      let r := extract t s₁.length s₂.length
      r.1.phase = 8 ∧ r.1.output.Nodup ∧
      (∀ v ∈ r.1.output, v < t.size) ∧
      Set.InjOn (nodeWord s₁ s₂ t) {v | v ∈ r.1.output} ∧
      (∀ w : List α, w ∈ irredundantSubwords s₁ s₂ ↔
        ∃ v ∈ r.1.output, nodeWord s₁ s₂ t v = w) ∧
      r.2 ≤ 32 * (s₁.length + s₂.length + 1) ∧
      (∀ fuel : ℕ, extractionSpace t
        (extractionRun t s₁.length s₂.length fuel default).1 ≤
          64 * (s₁.length + s₂.length + 1)))

end WantedExt.Biology.IrredundantCommonSubwordsWanted
