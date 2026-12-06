/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Lattice.Disjoint

/-! # Diploid path graph of read bipartitions -/

@[expose] public section

namespace WantedExt.Biology.DiploidPathGraphWanted

/-- Alignment entries use the alphabet of their site; `none` represents a gap. -/
abbrev Alignment (m n : ℕ) (alphabet : Fin n → Type*) :=
  Fin m → (j : Fin n) → Option (alphabet j)

/-- Activity includes gaps between the first and last informative entries. -/
def activeRows {m n : ℕ} {alphabet : Fin n → Type*} (M : Alignment m n alphabet)
    (j : Fin n) : Set (Fin m) :=
  {i | (∃ k : Fin n, k ≤ j ∧ M i k ≠ none) ∧
    ∃ k : Fin n, j ≤ k ∧ M i k ≠ none}

/-- A terminal read has its last informative entry here, or this is the final column. -/
def Terminal {m n : ℕ} {alphabet : Fin n → Type*} (M : Alignment m n alphabet)
    (i : Fin m) (j : Fin n) : Prop :=
  (M i j ≠ none ∧ ∀ k : Fin n, j < k → M i k = none) ∨ j.val + 1 = n

/-- The support retained between the active layer and the next column. -/
def nonterminalRows {m n : ℕ} {alphabet : Fin n → Type*} (M : Alignment m n alphabet)
    (j : Fin n) : Set (Fin m) :=
  activeRows M j \ {i | Terminal M i j}

/-- Two labelled, disjoint blocks covering the support; either block may be empty. -/
abbrev Bipartition {α : Type*} (A : Set α) :=
  {B : Set α × Set α // Disjoint B.1 B.2 ∧ B.1 ∪ B.2 = A}

/-- Shared reads retain their labelled side. -/
def Compatible {α : Type*} (B C : Set α × Set α) : Prop :=
  B.1 ∩ (C.1 ∪ C.2) ⊆ C.1 ∧ B.2 ∩ (C.1 ∪ C.2) ⊆ C.2

/-- Column and layer tags distinguish vertices with identical partition blocks. -/
inductive Vertex {m n : ℕ} {alphabet : Fin n → Type*} (M : Alignment m n alphabet) where
  | start
  | active (j : Fin n) (B : Bipartition (activeRows M j))
  | nonterminal (j : Fin n) (hj : j.val + 1 < n)
      (C : Bipartition (nonterminalRows M j))
  | finish

/-- Layer numbers in the order start, active, nonterminal, ..., active, end. -/
def layer {m n : ℕ} {alphabet : Fin n → Type*} {M : Alignment m n alphabet} :
    Vertex M → ℕ
  | .start => 0
  | .active j _ => 2 * j.val + 1
  | .nonterminal j _ _ => 2 * j.val + 2
  | .finish => 2 * n

/-- All permitted edges between consecutive layers. -/
def AllowedEdge {m n : ℕ} {alphabet : Fin n → Type*} {M : Alignment m n alphabet} :
    Vertex M → Vertex M → Prop
  | .start, .active j _ => j.val = 0
  | .active j B, .nonterminal k _ C => j = k ∧ Compatible B.val C.val
  | .nonterminal j _ C, .active k B => j.val + 1 = k.val ∧ Compatible C.val B.val
  | .active j _, .finish => j.val + 1 = n
  | _, _ => False

/-- The diploid path graph for an alignment matrix with no all-gap row or column.
Columns use zero-based indices, and `hn` supplies the nonempty column range needed for
the first and last layers. Active reads span their first through last informative sites;
terminal reads end at the current site or are in the final column. Each active layer
contains every labelled bipartition of its active support, and each nonfinal intermediate
layer contains every labelled bipartition of its active nonterminal support. Empty blocks
are allowed. The vertices occur in the order start, B₁, C₁, B₂, ..., Bₙ, end, as recorded
by `layer`. Edges are exactly the compatible Bⱼ → Cⱼ and Cⱼ → Bⱼ₊₁ pairs, together with
all start → B₁ and Bₙ → end pairs.

Source: J. Ebler, M. Haukness, T. Pesout, T. Marschall, B. Paten,
"Haplotype-aware diplotyping from noisy long reads", Genome Biology 20 (2019), 116,
Methods, "A graphical representation of read partitions", Lemma 1 and its proof,
https://doi.org/10.1186/s13059-019-1709-0 (PMCID: PMC6547545). -/
public def_wanted diploidPathGraph (m n : ℕ) (alphabet : Fin n → Type*) (M : Alignment m n alphabet)
    (hn : 0 < n)
    (hRows : ∀ i : Fin m, ∃ j : Fin n, M i j ≠ none)
    (hColumns : ∀ j : Fin n, ∃ i : Fin m, M i j ≠ none) :
    {G : Digraph (Vertex M) // ∀ u v, G.Adj u v ↔ AllowedEdge u v}

end WantedExt.Biology.DiploidPathGraphWanted
