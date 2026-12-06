/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.CollinearChaining
public import Mathlib.Data.Finset.Card

/-!
# Dynamic-programming chaining of collinear gene pairs

An integer-score instance of the MCScanX chaining algorithm on supplied matched gene pairs,
after tandem-array collapse. The finite anchor set has a duplicate-free enumeration sorted in
nonincreasing first rank; `scoreTable` processes it right to left, hence in increasing rank.
Chains are represented backwards, with their endpoint first.
-/

@[expose] public section

namespace WantedExt.Biology.CollinearChainingWanted

open Cslib.Bioinformatics.CollinearChaining

/-- Sum of consecutive gap counts in a backwards chain. -/
def consecutiveGaps (chain : List Anchor) : ℕ :=
  ((chain.tail.zip chain).map (fun p => gaps p.1 p.2)).sum

/-- Reflect second-chromosome ranks in `1, …, bound`; this is a translation of negated ranks. -/
def reverseAnchor (bound : ℕ) (v : Anchor) : Anchor :=
  { v with second := bound + 1 - v.second }

/-- Greedy extraction with arbitrary tie breaking: choose a highest-scoring admissible chain,
report it when its score is at least `threshold`, remove its anchors, and repeat. The empty
output means that no remaining chain meets the non-strict reporting threshold. -/
def GreedyBlocks (gapLimit : ℕ) (penalty threshold : ℤ) (remaining : List Anchor) :
    List (List Anchor) → Prop
  | [] =>
      ∀ v rest, v ∈ remaining → (∀ u ∈ rest, u ∈ remaining) →
        (v :: rest).IsChain (fun b a => Admissible gapLimit a b) →
        chainScore penalty v rest < threshold
  | chain :: blocks =>
      ∃ v rest, chain = v :: rest ∧ v ∈ remaining ∧
        (∀ u ∈ rest, u ∈ remaining) ∧
        chain.IsChain (fun b a => Admissible gapLimit a b) ∧
        threshold ≤ chainScore penalty v rest ∧
        (∀ u tail, u ∈ remaining → (∀ w ∈ tail, w ∈ remaining) →
          (u :: tail).IsChain (fun b a => Admissible gapLimit a b) →
          chainScore penalty u tail ≤ chainScore penalty v rest) ∧
        GreedyBlocks gapLimit penalty threshold
          (remaining.filter (fun u => decide (u ∉ chain))) blocks

/-- **Dynamic-programming chaining of collinear gene pairs.** For a finite set of matched
pairs with positive chromosome ranks and positive integer match scores, and a negative integer
gap penalty, the singleton-or-extension recurrence computes an attained maximum score for every
endpoint. The score is the sum of match scores plus the penalty times the sum of consecutive
maximum gaps, with the strict cutoff `gaps < gapLimit`.

For either orientation the recurrence inspects exactly `|A| (|A| - 1) / 2` predecessors, giving
quadratic time in the unit-cost model. Sorting, arithmetic bit costs, and repeated computations
during block extraction are outside this count. A bound on the second ranks permits reflection
`j ↦ bound + 1 - j`, equivalent to `j ↦ -j` for comparisons and intervening-gene counts.
Greedy extraction terminates with anchor-disjoint blocks and no remaining reportable chain;
Non-overlap is modelled as anchor-disjointness through greedy removal of used anchors, the
convention adopted here for the source's "Non-overlapping chains".

The MCScanX defaults are the instance `weight = 50`, `penalty = -1`, `gapLimit = 25`.
At reporting threshold `250`, every reported block has at least five anchors. A gapless chain
of five anchors scores exactly `250` and meets both the minimum-five and non-strict score gates.
The non-strict boundary is the convention adopted here; the source does not settle it.

Source: Y. Wang et al., "MCScanX: a toolkit for detection and evolutionary analysis of gene
synteny and collinearity", Nucleic Acids Res. 40 (2012), e49, Materials and Methods,
"The MCScanX algorithm", https://doi.org/10.1093/nar/gkr1293. -/
theorem_wanted collinear_chaining (A : Finset Anchor) (anchors : List Anchor)
    (gapLimit bound : ℕ) (penalty : ℤ)
    (henum : ∀ v, v ∈ anchors ↔ v ∈ A) (hnodup : anchors.Nodup)
    (hpairs : ∀ u ∈ A, ∀ v ∈ A, u.first = v.first → u.second = v.second → u = v)
    (hsorted : anchors.Pairwise (fun v u => u.first ≤ v.first))
    (hranks : ∀ v ∈ A, 0 < v.first ∧ 0 < v.second)
    (hpositive : ∀ v ∈ A, 0 < v.weight) (hpenalty : penalty < 0)
    (hbound : ∀ v ∈ A, v.second ≤ bound) :
    (∀ v rest, chainScore penalty v rest =
      ((v :: rest).map Anchor.weight).sum + penalty * (consecutiveGaps (v :: rest) : ℤ)) ∧
    (∀ u ∈ A, ∀ v ∈ A,
      Admissible gapLimit (reverseAnchor bound u) (reverseAnchor bound v) ↔
        u.first < v.first ∧ v.second < u.second ∧
          max (v.first - u.first - 1) (u.second - v.second - 1) < gapLimit) ∧
    (∀ reversed : Bool,
      let oriented := if reversed then anchors.map (reverseAnchor bound) else anchors
      let table := (scoreTable gapLimit penalty oriented).ret
      (∀ v s, (v, s) ∈ table →
        v ∈ oriented ∧ IsBestScore gapLimit penalty oriented v s) ∧
      (∀ v ∈ oriented, ∃ s, (v, s) ∈ table) ∧
      (∀ v s, (v, s) ∈ table →
        v.weight ≤ s ∧
        (∀ u t, (u, t) ∈ table → Admissible gapLimit u v →
          extension penalty u v t ≤ s) ∧
        (s = v.weight ∨ ∃ u t, (u, t) ∈ table ∧ Admissible gapLimit u v ∧
          s = extension penalty u v t)) ∧
      2 * (scoreTable gapLimit penalty oriented).time = A.card * (A.card - 1) ∧
      (∀ threshold : ℤ, ∃ blocks : List (List Anchor),
        GreedyBlocks gapLimit penalty threshold oriented blocks ∧
        blocks.Pairwise (fun c d => ∀ u ∈ c, u ∉ d) ∧ blocks.length ≤ A.card) ∧
      (∀ blocks : List (List Anchor), (∀ v ∈ oriented, v.weight = 50) →
        GreedyBlocks 25 (-1) 250 oriented blocks → ∀ chain ∈ blocks, 5 ≤ chain.length)) ∧
    (∀ v rest, (v :: rest).IsChain (fun b a => Admissible 25 a b) →
      (∀ u ∈ v :: rest, u.weight = 50) → (v :: rest).length = 5 →
      consecutiveGaps (v :: rest) = 0 →
      chainScore (-1) v rest = 250 ∧ 5 ≤ (v :: rest).length ∧
        (250 : ℤ) ≤ chainScore (-1) v rest)

end WantedExt.Biology.CollinearChainingWanted
