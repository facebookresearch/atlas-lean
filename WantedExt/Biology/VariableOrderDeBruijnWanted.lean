/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Lex

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.VariableOrderDeBruijnWanted

open Cslib.Bioinformatics.Assembly.DeBruijn

/-- Keep the last `k` symbols of a node label. -/
def shorter {α : Type*} (v : List α) (k : ℕ) : List α :=
  v.drop (v.length - k)

/-- Labelled matrix rows, including terminal dummies, using edge-word length `K + 1`. -/
def rowEdges {α : Type*} (K : ℕ) (rows : List (List α)) :
    List ((List α × List α) × Option α) :=
  rows.flatMap fun w => (deBruijnEdges (K + 1) w).map fun e => (e, w.getLast?)

/-- Distinct order-`k` node labels represented by the maximum-order rows. -/
def nodes {α : Type*} [DecidableEq α] (K : ℕ) (rows : List (List α))
    (k : ℕ) : Finset (List α) :=
  ((rowEdges K rows).map fun e => shorter e.1.1 k).toFinset

/-- All represented order-`k` extensions of `v`, with duplicates removed. -/
def longer {α : Type*} [DecidableEq α] (K : ℕ) (rows : List (List α))
    (v : List α) (k : ℕ) : Finset (List α) :=
  (nodes K rows k).filter fun u => v <:+ u

/-- An ordinary labelled out-edge; terminal sentinel rows are absent edges. -/
def HasOutEdge {α : Type*} (K : ℕ) (sentinel : α) (rows : List (List α))
    (v : List α) (a : α) : Prop :=
  a ≠ sentinel ∧
    ∃ e ∈ rowEdges K rows, shorter e.1.1 v.length = v ∧ e.2 = some a

/-- Follow an ordinary labelled edge, returning `none` when it is absent. -/
noncomputable def forward {α : Type*} (K : ℕ) (sentinel : α)
    (rows : List (List α)) (v : List α) (a : α) : Option (List α) := by
  classical
  exact if HasOutEdge K sentinel rows v a then
    some (shorter (v ++ [a]) v.length) else none

/-- Distinct in-neighbours, excluding sentinel-labelled terminal rows. -/
def backward {α : Type*} [DecidableEq α] (K : ℕ) (sentinel : α)
    (rows : List (List α)) (v : List α) : Finset (List α) :=
  (((rowEdges K rows).filter fun e =>
    e.2 ≠ some sentinel ∧ shorter e.1.2 v.length = v).map
    fun e => shorter e.1.1 v.length).toFinset

/-- The last symbol of a label; the order-zero label has none. -/
def lastchar {α : Type*} (v : List α) : Option α := v.getLast?

/-- Select a maximum-order extension; `none` as the edge label denotes the wildcard. -/
noncomputable def maxlen {α : Type*} [DecidableEq α] (K : ℕ) (sentinel : α)
    (rows : List (List α)) (choose : Finset (List α) → Option (List α))
    (v : List α) (a : Option α) : Option (List α) := by
  classical
  exact choose ((longer K rows v K).filter fun u =>
    match a with
    | none => True
    | some b => HasOutEdge K sentinel rows u b)

/-- Co-lexicographic source order, with final-symbol tie breaking. -/
def RowLE {α : Type*} [LinearOrder α] (w z : List α) : Prop :=
  w.dropLast.reverse < z.dropLast.reverse ∨
    (w.dropLast = z.dropLast ∧ w ≤ z)

/-- A start dummy belongs to a complete sentinel-prefix chain ending at an ordinary source. -/
def IsStartDummy {α : Type*} (K : ℕ) (sentinel : α)
    (rows : List (List α)) (w : List α) : Prop :=
  ∃ s : List α, s.length = K ∧ sentinel ∉ s ∧
    (∃ z ∈ rows, z.dropLast = s) ∧
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
      w = List.replicate (K + 1 - j) sentinel ++ s.take j) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ K →
      List.replicate (K + 1 - j) sentinel ++ s.take j ∈ rows

/-- Ordinary sources have incoming support and sentinel-free targets have outgoing support.
Rows containing the sentinel are complete start-chain dummies or terminal dummies. -/
def SentinelPadding {α : Type*} (K : ℕ) (sentinel : α)
    (rows : List (List α)) : Prop :=
  (∀ w ∈ rows, sentinel ∉ w.dropLast → ∃ z ∈ rows, z.tail = w.dropLast) ∧
    (∀ w ∈ rows, sentinel ∉ w.tail → ∃ z ∈ rows, z.dropLast = w.tail) ∧
    (∀ w ∈ rows, sentinel ∈ w →
      IsStartDummy K sentinel rows w ∨
        (sentinel ∉ w.dropLast ∧ w.getLast? = some sentinel))

/-- A terminal dummy is the only row of its maximum-order source node. -/
def TerminalUnique {α : Type*} (sentinel : α) (rows : List (List α)) : Prop :=
  ∀ w ∈ rows, w.getLast? = some sentinel →
    ∀ z ∈ rows, z.dropLast = w.dropLast → z = w

/-- A maximal nonempty block of rows with the given suffix label, using half-open indices. -/
def IsNodeInterval {α : Type*} (rows : List (List α)) (v : List α)
    (i j : ℕ) : Prop :=
  i < j ∧ j ≤ rows.length ∧ ∀ r : Fin rows.length,
    shorter rows[r].dropLast v.length = v ↔ i ≤ r.val ∧ r.val < j

/-- Variable-order navigation in a padded BOSS de Bruijn matrix reduces to maximum-order
navigation and suffix truncation. All orders share maximal intervals of the same rows, and
`n` maximum-order nodes occupy at most `σ * n` rows. Here `σ` counts ordinary symbols only;
the alphabet additionally contains its least sentinel. The ordinary alphabet is nonempty:
a singleton terminal node would otherwise violate the row bound when `σ = 0`.

Rows are distinct length-`K + 1` words, sorted co-lexicographically by their sources with
final-symbol ties. `SentinelPadding` records incoming support for ordinary sources, outgoing
support for sentinel-free targets, and complete start-dummy chains anchored at represented
ordinary sources. Those chains supply incoming support to their intermediate sources and
connect their targets to the next source; the all-sentinel start source needs no incoming
row. Terminal dummies are singleton source blocks and need no row starting at their target.
Their sentinel labels never represent edges, but their rows remain in intervals and counts.

`choose` selects any member of a nonempty candidate set and returns `none` exactly for an
empty set. Absent edges propagate `none`. Backward navigation takes finite unions and images
to remove duplicates. The last-character identity requires positive order; forward and
backward also cover order zero. Maximum-order nodes use the primitives directly.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane,
"Variable-order de Bruijn graphs" (2014), Sections 3–4,
https://doi.org/10.48550/arXiv.1411.2718. -/
public theorem_wanted variableOrder_navigation_reduction {α : Type*}
    [LinearOrder α] [Fintype α] (σ K : ℕ) (sentinel : α)
    (rows : List (List α)) (choose : Finset (List α) → Option (List α))
    (hσ : Fintype.card α = σ + 1) (hσpos : 0 < σ)
    (hsentinel : ∀ a : α, sentinel ≤ a)
    (hlength : ∀ w ∈ rows, w.length = K + 1) (hdistinct : rows.Nodup)
    (hsorted : rows.Pairwise RowLE) (hpadding : SentinelPadding K sentinel rows)
    (hterminal : TerminalUnique sentinel rows)
    (hchoose : ∀ s : Finset (List α),
      (choose s = none ↔ s = ∅) ∧ ∀ u, choose s = some u → u ∈ s) :
    rows.length ≤ σ * (nodes K rows K).card ∧
    (∀ k, k ≤ K → ∀ v ∈ nodes K rows k,
      ∃ i j, IsNodeInterval rows v i j) ∧
    (∀ k, k < K → ∀ v ∈ nodes K rows k,
      (∀ a : α, forward K sentinel rows v a =
        (maxlen K sentinel rows choose v (some a)).bind fun u =>
          (forward K sentinel rows u a).map fun w => shorter w k) ∧
      (0 < k → lastchar v = (maxlen K sentinel rows choose v none).bind lastchar) ∧
      backward K sentinel rows v = (longer K rows v (k + 1)).biUnion fun u =>
        match maxlen K sentinel rows choose u none with
        | none => ∅
        | some w => (backward K sentinel rows w).image fun p => shorter p k)

end WantedExt.Biology.VariableOrderDeBruijnWanted
