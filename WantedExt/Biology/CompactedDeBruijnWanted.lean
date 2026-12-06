/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import CSLibExt.Bioinformatics.Assembly.DeBruijn

/-! # Unitigs and compaction of a node-centric de Bruijn graph -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.CompactedDeBruijnWanted

open Cslib.Bioinformatics.Assembly.DeBruijn

/-- DNA words, with `0`, `1`, `2`, `3` encoding A, C, G, T. -/
abbrev Word := List (Fin 4)

/-- The node-centric graph on a set of equal-length words. -/
def Edge (K : Finset Word) (u v : Word) : Prop :=
  u ∈ K ∧ v ∈ K ∧ (kmerEdge u).2 = (kmerEdge v).1

/-- An edge whose source has one successor and whose target has one predecessor. -/
def Forced (K : Finset Word) (u v : Word) : Prop :=
  Edge K u v ∧ (∀ w, Edge K u w → w = v) ∧ (∀ w, Edge K w v → w = u)

/-- A linear traversal, or one traversal of a circle with an arbitrarily chosen origin. -/
structure Unitig where
  words : List Word
  circular : Bool
  deriving DecidableEq

/-- Circular unitigs close by a forced edge; linear ones cannot extend at either end. -/
def IsUnitig (K : Finset Word) (U : Unitig) : Prop :=
  U.words.Nodup ∧ (∀ w ∈ U.words, w ∈ K) ∧ U.words.IsChain (Forced K) ∧
    ∃ first last, U.words.head? = some first ∧ U.words.getLast? = some last ∧
      if U.circular then Forced K last first
      else (¬ ∃ w, Forced K w first) ∧ (¬ ∃ w, Forced K last w)

/-- The linear label also supplies an unrolling of a circular unitig. -/
def label (U : Unitig) : Word :=
  spell U.words

/-- The `(k-1)`-suffix of one label equals the `(k-1)`-prefix of the next. -/
def CompactedEdge (k : ℕ) (U V : Unitig) : Prop :=
  (label U).drop ((label U).length - (k - 1)) = (label V).take (k - 1)

/-- A position inside a selected unitig, including possible walk endpoints. -/
abbrev Position (C : Finset Unitig) :=
  (U : { U : Unitig // U ∈ C }) × Fin U.val.words.length

/-- Advance inside a label, or pass from its last position to the next label's first.
The latter includes the closing step of a circular unitig. -/
def ResolutionStep (k : ℕ) (C : Finset Unitig) (p q : Position C) : Prop :=
  (p.1 = q.1 ∧ q.2.val = p.2.val + 1) ∨
    (p.2.val + 1 = p.1.val.words.length ∧ q.2.val = 0 ∧
      CompactedEdge k p.1.val q.1.val)

/-- Reading successive length-`k` windows from the visited labels. -/
def expand (k : ℕ) {C : Finset Unitig} (P : List (Position C)) : List Word :=
  P.map fun p => ((label p.1.val).drop p.2.val).take k

/-- Finite walks, including the empty walk and repeated vertices. -/
def IsWalk (K : Finset Word) (W : List Word) : Prop :=
  (∀ w ∈ W, w ∈ K) ∧ W.IsChain (Edge K)

/-- Compaction together with its partition, label, walk, and size guarantees. -/
structure IsCompaction (k : ℕ) (K : Finset Word) (C : Finset Unitig) : Prop where
  unitigs : ∀ U ∈ C, IsUnitig K U
  partition : ∀ w ∈ K, ∃! U, U ∈ C ∧ w ∈ U.words
  circularComponents : ∀ U, IsUnitig K U → U.circular = true →
    ∃! V, V ∈ C ∧ V.circular = true ∧ ∀ w, w ∈ V.words ↔ w ∈ U.words
  labels : ∀ U ∈ C,
    (label U).length = k + U.words.length - 1 ∧
      kmers k (label U) = U.words ∧
      deBruijnEdges (k + 1) (label U) = U.words.zip U.words.tail
  walks : ∀ W, IsWalk K W ↔
    ∃! P : List (Position C), P.IsChain (ResolutionStep k C) ∧ expand k P = W
  spelledStrings : ∀ s : Word,
    (∃ W, IsWalk K W ∧ spell W = s) ↔
      ∃ P : List (Position C), P.IsChain (ResolutionStep k C) ∧ spell (expand k P) = s
  cardinality : C.card ≤ K.card

/-- Every finite set of positive-length DNA `k`-mers admits a unitig compaction: maximal
non-branching linear paths and single circular components partition the vertices, their labels
spell their `k`-mers, walks correspond uniquely at `k`-mer resolution with the same spelled
strings, and the number of compacted vertices is at most the number of original vertices.

Finiteness is explicit in `Finset`; the empty set is allowed. A circle is stored once with a
chosen origin, and its label has length `k + ℓ - 1` for that unrolling. Position walks can begin
or end inside any unitig and can traverse a circle repeatedly. This is the directed,
node-centric formulation. The sequencing variant identifies reverse complements in a
bidirected graph with orientation retained; it is not an unoriented quotient of these walks.
BCALM 2's minimizer bucketing and fragment gluing provide algorithmic context.

Sources: R. Chikhi, A. Limasset, P. Medvedev, "Compacting de Bruijn graphs from sequencing data
quickly and in low memory", Bioinformatics 32(12) (2016), i201–i208,
https://doi.org/10.1093/bioinformatics/btw279; P. A. Pevzner, H. Tang, M. S. Waterman,
"An Eulerian path approach to DNA fragment assembly", PNAS 98 (2001), 9748–9753. -/
public theorem_wanted exists_unitig_compaction (k : ℕ) (hk : 1 ≤ k) (K : Finset Word)
    (hK : ∀ w ∈ K, w.length = k) :
    ∃ C : Finset Unitig, IsCompaction k K C

end WantedExt.Biology.CompactedDeBruijnWanted
