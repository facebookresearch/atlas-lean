/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixTree
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Set.Card

/-! # Irredundant common subwords and matching statistics -/

@[expose] public section

namespace WantedExt.Biology.IrredundantCommonSubwordsWanted

open Cslib.Algorithms.Lean

/-- A nonempty contiguous word starts at the one-based position `k` in `s`. -/
def OccursAt {α : Type*} (s w : List α) (k : ℕ) : Prop :=
  0 < w.length ∧ 1 ≤ k ∧ k - 1 + w.length ≤ s.length ∧
    w <+: SuffixArray.suffix s (k - 1)

/-- A nonempty word occurs in both strings, as detected by their suffix trees. -/
def CommonSubword {α : Type*} [DecidableEq α] (s₁ s₂ w : List α) : Prop :=
  0 < w.length ∧
    (SuffixTree.suffixTree s₁).hasPrefix (w.map some) = true ∧
    (SuffixTree.suffixTree s₂).hasPrefix (w.map some) = true

/-- The occurrence at `k` is contained in an occurrence of a different common word. -/
def CoveredAt {α : Type*} [DecidableEq α] (s₁ s₂ s w : List α) (k : ℕ) : Prop :=
  ∃ v : List α, CommonSubword s₁ s₂ v ∧ v ≠ w ∧
    ∃ p : ℕ, OccursAt s v p ∧ p ≤ k ∧ k + w.length ≤ p + v.length

/-- An occurrence is not contained in any occurrence of another common word. -/
def UncoveredAt {α : Type*} [DecidableEq α] (s₁ s₂ s w : List α) (k : ℕ) : Prop :=
  OccursAt s w k ∧ ¬ CoveredAt s₁ s₂ s w k

/-- Common words with an uncovered occurrence in at least one of the two strings. -/
def irredundantCommonSubwords {α : Type*} [DecidableEq α] (s₁ s₂ : List α) :
    Set (List α) :=
  {w | CommonSubword s₁ s₂ w ∧
    ((∃ k : ℕ, UncoveredAt s₁ s₂ s₁ w k) ∨
      (∃ k : ℕ, UncoveredAt s₁ s₂ s₂ w k))}

/-- The longest common word starting at `i`; zero if none exists or `i` is invalid. -/
noncomputable def matchingStatistics {α : Type*} [DecidableEq α]
    (s₁ s₂ : List α) (i : ℕ) : ℕ := by
  classical
  exact ((Finset.range (s₁.length + 1)).filter fun ℓ =>
    ∃ w : List α, CommonSubword s₁ s₂ w ∧ OccursAt s₁ w i ∧ ℓ = w.length).sup id

/-- Superimpose the scores `|w| - j + 1` at `k + j - 1` for every occurrence of each
word in `W`. All possible scores lie in `0, …, |s|`; an empty maximum is zero. -/
noncomputable def superposition {α : Type*} (s : List α) (W : Set (List α))
    (i : ℕ) : ℕ := by
  classical
  exact ((Finset.range (s.length + 1)).filter fun ℓ =>
    ∃ w ∈ W, ∃ k j : ℕ, OccursAt s w k ∧ 1 ≤ j ∧ j ≤ w.length ∧
      k + j - 1 = i ∧ ℓ = w.length - j + 1).sup id

/-- A compact tree node. `sample` describes its path by a suffix and a depth;
`leaf` is absent at internal nodes. Suffix offsets and node IDs are zero-based. -/
structure TreeNode where
  parent : ℕ
  depth : ℕ
  sample : Bool × ℕ
  leaf : Option (Bool × ℕ)
  deriving Inhabited

/-- `false` selects the first string, `true` the second. -/
def sourceString {α : Type*} (s₁ s₂ : List α) (c : Bool) : List α :=
  if c then s₂ else s₁

/-- Two distinct terminators separate the two sets of suffixes. -/
def suffixKey {α : Type*} (s₁ s₂ : List α) (c : Bool) (k : ℕ) : List (Sum α Bool) :=
  ((sourceString s₁ s₂ c).drop k).map Sum.inl ++ [Sum.inr c]

/-- The node's path; this decoder is specification data, outside extraction. -/
def nodeKey {α : Type*} (s₁ s₂ : List α) (v : TreeNode) : List (Sum α Bool) :=
  (suffixKey s₁ s₂ v.sample.1 v.sample.2).take v.depth

/-- A supplied compact generalized suffix tree, numbered with parents before children.
The conditions describe its edges, branching and exactly one leaf per terminated suffix. -/
def GeneralizedSuffixTree {α : Type*} (s₁ s₂ : List α) (t : Array TreeNode) : Prop :=
  0 < t.size ∧ (t.getD 0 default).parent = 0 ∧ (t.getD 0 default).depth = 0 ∧
  (∀ v, v < t.size →
    let a := t.getD v default
    a.sample.2 ≤ (sourceString s₁ s₂ a.sample.1).length ∧
    (nodeKey s₁ s₂ a).length = a.depth ∧
    (v ≠ 0 → a.parent < v ∧ (t.getD a.parent default).depth < a.depth ∧
      nodeKey s₁ s₂ (t.getD a.parent default) <+: nodeKey s₁ s₂ a) ∧
    (match a.leaf with
      | some (c, k) => k ≤ (sourceString s₁ s₂ c).length ∧
          nodeKey s₁ s₂ a = suffixKey s₁ s₂ c k ∧
          ¬ ∃ u, u < t.size ∧ u ≠ 0 ∧ (t.getD u default).parent = v
      | none => ∃ u z, u < t.size ∧ z < t.size ∧ u ≠ 0 ∧ z ≠ 0 ∧ u ≠ z ∧
          (t.getD u default).parent = v ∧ (t.getD z default).parent = v)) ∧
  (∀ u v, u < t.size → v < t.size → u ≠ 0 → v ≠ 0 → u ≠ v →
    (t.getD u default).parent = (t.getD v default).parent →
    (nodeKey s₁ s₂ (t.getD u default))[(t.getD (t.getD u default).parent default).depth]? ≠
      (nodeKey s₁ s₂ (t.getD v default))[(t.getD (t.getD v default).parent default).depth]?) ∧
  (∀ c k, k ≤ (sourceString s₁ s₂ c).length →
    ∃! v, v < t.size ∧ (t.getD v default).leaf = some (c, k))

/-- Word denoted by a node ID, without either terminator. -/
def nodeWord {α : Type*} (s₁ s₂ : List α) (t : Array TreeNode) (v : ℕ) : List α :=
  let a := t.getD v default
  ((sourceString s₁ s₂ a.sample.1).drop a.sample.2).take a.depth

/-- Machine storage. Masks record descendant colours; `best` records the deepest mixed
ancestor, and `first`/`second` index these ancestors by suffix offset. -/
structure ExtractionState where
  phase : ℕ := 0
  index : ℕ := 0
  furthest : ℕ := 0
  masks : Array (Bool × Bool) := #[]
  best : Array ℕ := #[]
  marked : Array Bool := #[]
  first : Array ℕ := #[]
  second : Array ℕ := #[]
  output : List ℕ := []
  deriving Inhabited

/-- Advance between passes, resetting the interval scan. -/
def nextPass (x : ExtractionState) : ExtractionState :=
  { x with phase := x.phase + 1, index := 0, furthest := 0 }

/-- One bounded block of word-RAM instructions: scalar arithmetic, comparisons, random
array reads/writes, one-cell allocation or list cons. Arrays are mutable RAM storage in
this model; this is not a claim about evaluation costs of Lean's persistent values.
Phases allocate cells, propagate colours backwards, propagate mixed ancestors forwards,
scan each string's maximal intervals, then emit each marked node once. -/
def extractionStep (t : Array TreeNode) (n m : ℕ) (x : ExtractionState) : ExtractionState :=
  match x.phase with
  | 0 => if x.index < t.size then
      { x with index := x.index + 1, masks := x.masks.push (false, false),
               best := x.best.push 0, marked := x.marked.push false }
    else nextPass x
  | 1 => if x.index < n + 1 then
      { x with index := x.index + 1, first := x.first.push 0 }
    else nextPass x
  | 2 => if x.index < m + 1 then
      { x with index := x.index + 1, second := x.second.push 0 }
    else nextPass x
  | 3 => if x.index < t.size then
      let v := t.size - 1 - x.index
      let a := t.getD v default
      let b := x.masks.getD v (false, false)
      let c := match a.leaf with
        | none => b
        | some (side, _) => (b.1 || !side, b.2 || side)
      let masks := x.masks.setIfInBounds v c
      let p := masks.getD a.parent (false, false)
      { x with index := x.index + 1,
               masks := if v = 0 then masks else
                 masks.setIfInBounds a.parent (p.1 || c.1, p.2 || c.2) }
    else nextPass x
  | 4 => if x.index < t.size then
      let v := x.index
      let a := t.getD v default
      let c := x.masks.getD v (false, false)
      let b := if c.1 && c.2 then v else x.best.getD a.parent 0
      let y := { x with index := v + 1, best := x.best.setIfInBounds v b }
      match a.leaf with
      | none => y
      | some (side, k) => if side then { y with second := y.second.setIfInBounds k b }
          else { y with first := y.first.setIfInBounds k b }
    else nextPass x
  | 5 | 6 =>
      let len := if x.phase = 5 then n else m
      let positions := if x.phase = 5 then x.first else x.second
      if x.index < len then
        let v := positions.getD x.index 0
        let d := (t.getD v default).depth
        let endpoint := x.index + d
        { x with index := x.index + 1, furthest := max x.furthest endpoint,
                 marked := if 0 < d ∧ x.furthest < endpoint then
                   x.marked.setIfInBounds v true else x.marked }
      else nextPass x
  | 7 => if x.index < t.size then
      { x with index := x.index + 1,
               output := if x.marked.getD x.index false then x.index :: x.output else x.output }
    else nextPass x
  | _ => x

/-- Execute at most `fuel` transitions, stopping as soon as phase eight is reached.
The returned counter counts executed transitions, rather than a supplied cost annotation. -/
def extractionRun (t : Array TreeNode) (n m : ℕ) :
    ℕ → ExtractionState → ExtractionState × ℕ
  | 0, x => (x, 0)
  | fuel + 1, x => if x.phase = 8 then (x, 0) else
      let (y, steps) := extractionRun t n m fuel (extractionStep t n m x)
      (y, steps + 1)

/-- Live RAM cells, including the supplied tree and output, plus fixed scalar registers.
A node occupies six cells, a colour mask two, and a list cons two. -/
def extractionSpace (t : Array TreeNode) (x : ExtractionState) : ℕ :=
  6 * t.size + 2 * x.masks.size + x.best.size + x.marked.size +
    x.first.size + x.second.size + 2 * x.output.length + 16

/-- The specified extraction algorithm, with a linear transition budget. -/
def extract (t : Array TreeNode) (n m : ℕ) : ExtractionState × ℕ :=
  extractionRun t n m (32 * (n + m + 1)) default

/-- For finite strings, irredundancy means a nonempty common word has an uncovered
occurrence in either string. Superimposing every irredundant word's decreasing score
vector on every occurrence in the first string reconstructs its matching statistics.
Any such word with an uncovered occurrence specifically in the first string is necessary.
There are at most `s₁.length + s₂.length` irredundant words.

The specified machine extracts exactly these words from any supplied compact generalized
suffix tree. It halts within `32 * (s₁.length + s₂.length + 1)` bounded instruction blocks,
using at most `64 * (s₁.length + s₂.length + 1)` live RAM cells at every intermediate state.
Each block has a fixed number of word-RAM instructions; indices and arithmetic fit in
words of logarithmic size. Output consists of unique node descriptors; materializing
all decoded word lists is outside the bound. Tree construction is outside extraction,
in particular the imported naive `SuffixTree.suffixTree` constructor.

Positions and score indices are one-based, with `k + j - 1 = i`. Empty input strings
are allowed and an empty maximum is zero. Tree indices and suffix offsets are zero-based.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012), 34, Definition 1, Proposition 1
and complexity analysis, https://doi.org/10.1186/1748-7188-7-34. -/
public theorem_wanted matchingStatistics_eq_superposition_and_linear_extraction
    {α : Type*} [DecidableEq α] (s₁ s₂ : List α) :
    (∀ i : ℕ, 1 ≤ i → i ≤ s₁.length →
      matchingStatistics s₁ s₂ i =
        superposition s₁ (irredundantCommonSubwords s₁ s₂) i) ∧
    (∀ w ∈ irredundantCommonSubwords s₁ s₂,
      (∃ k : ℕ, UncoveredAt s₁ s₂ s₁ w k) →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ s₁.length ∧
        superposition s₁ (irredundantCommonSubwords s₁ s₂ \ {w}) i <
          matchingStatistics s₁ s₂ i) ∧
    (irredundantCommonSubwords s₁ s₂).Finite ∧
    (irredundantCommonSubwords s₁ s₂).ncard ≤ s₁.length + s₂.length ∧
    (∃ t : Array TreeNode, GeneralizedSuffixTree s₁ s₂ t) ∧
    (∀ t : Array TreeNode, GeneralizedSuffixTree s₁ s₂ t →
      let r := extract t s₁.length s₂.length
      r.1.phase = 8 ∧ r.1.output.Nodup ∧
      (∀ v ∈ r.1.output, v < t.size) ∧
      Set.InjOn (nodeWord s₁ s₂ t) {v | v ∈ r.1.output} ∧
      (∀ w : List α, w ∈ irredundantCommonSubwords s₁ s₂ ↔
        ∃ v ∈ r.1.output, nodeWord s₁ s₂ t v = w) ∧
      r.2 ≤ 32 * (s₁.length + s₂.length + 1) ∧
      (∀ fuel : ℕ, extractionSpace t
        (extractionRun t s₁.length s₂.length fuel default).1 ≤
          64 * (s₁.length + s₂.length + 1)))

end WantedExt.Biology.IrredundantCommonSubwordsWanted
