/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijn
public import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnIndex
public import CSLibExt.Bioinformatics.Indexing.BWT
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Fintype.Card

/-!
# Compressed de Bruijn graph construction from an FM-index

Beller and Ohlebusch construct the implicit compressed de Bruijn graph of a text directly from the
wavelet-tree FM-index of its Burrows--Wheeler transform.  They then turn that representation into an
explicit adjacency graph, search patterns through the FM-index, and traverse predecessor edges from
the nodes hit by a search.

The existing proved modules define the compressed graph and its implicit node records, prove the
branching characterization and the bit-vector interval test, and verify that a record denotes the
right suffix-array interval.  This target states the remaining algorithmic result.  The construction
functions take only the order and the BWT (plus the implicit records for the later algorithms), not
the original text.  Their specifications compare the outputs with the canonical compressed graph of
the text whose BWT was supplied.

The second component returned by each construction counts the wavelet-tree interval, LF, rank,
select and `Psi` operations of Algorithms 1--3, with constant-time list/queue bookkeeping.
The common constant in the target is uniform over the order and input text for a fixed finite
alphabet.
`Nat.log 2` records the logarithmic alphabet factor; the sentinel makes the indexed alphabet have at
least two symbols.

Source: T. Beller and E. Ohlebusch, "A representation of a compressed de Bruijn graph for pan-genome
analysis that enables search", *Algorithms for Molecular Biology* 11 (2016), article 20, Lemmas 1--4
and Algorithms 1--4, <https://doi.org/10.1186/s13015-016-0083-7>.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.CompressedDeBruijnFMIndexWanted

open Cslib.Bioinformatics.Assembly.CompressedDeBruijn
open Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex
open Cslib.Bioinformatics.Assembly.DeBruijn (spell)
open Cslib.Bioinformatics.Indexing.BWT

local instance {σ : Type*} [Primcodable σ] : Primcodable (WithBot σ) :=
  inferInstanceAs (Primcodable (Option σ))

/-- A node of the compressed de Bruijn graph: a maximal chain of `k`-mers. -/
abbrev CompressedNode (σ : Type*) := List (List (WithBot σ))

/-- The source's four-integer implicit node record `(len, lb, size, suffix_lb)`. -/
abbrev ImplicitRecord := ℕ × ℕ × ℕ × ℕ

/-- An explicit compressed graph as its node list and directed edge list. -/
abbrev ExplicitGraph (σ : Type*) :=
  List (CompressedNode σ) × List (CompressedNode σ × CompressedNode σ)

/-- Input available to the implicit construction: the order `k` and the BWT stored by the
FM-index. -/
abbrev FMInput (σ : Type*) := ℕ × List (WithBot σ)

/-- Input available after the implicit construction: the FM-index input and its node records. -/
abbrev IndexedInput (σ : Type*) := FMInput σ × List ImplicitRecord

/-- Input to pattern search: the indexed graph and a sentinel-free pattern. -/
abbrev SearchInput (σ : Type*) := IndexedInput σ × List σ

/-- Input to one backward graph traversal step: the indexed graph and a compressed node. -/
abbrev TraverseInput (σ : Type*) := IndexedInput σ × CompressedNode σ

/-- Convert the repository's named record to the four integers stored by the source. -/
def recordOf (R : NodeRecord) : ImplicitRecord :=
  (R.len, R.lb, R.size, R.suffixLb)

/-- The records `G` are exactly one record per canonical compressed node of order `k` of `S`.
The equivalence supplies the source's unique node identifiers without storing node strings in
`G`. -/
def IsImplicitRepresentation {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    (G : List ImplicitRecord) : Prop :=
  ∃ e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P},
    ∀ i, G.get i = recordOf (nodeRecord k S (spell (e i).1))

/-- `E` lists every canonical compressed node and exactly the canonical compressed edges, without
repetitions. -/
def IsExplicitRepresentation {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    (E : ExplicitGraph σ) : Prop :=
  E.1.Nodup ∧
    (∀ P, P ∈ E.1 ↔ IsCompressedNode k S P) ∧
    E.2.Nodup ∧
    ∀ P Q, (P, Q) ∈ E.2 ↔
      IsCompressedNode k S P ∧ IsCompressedNode k S Q ∧ CompressedAdj k S P Q

/-- Correctness of a pattern search.  When `pattern` occurs in the indexed text, the result has
one entry for each consecutive `k`-mer of `pattern`; that `k`-mer belongs to the corresponding
canonical compressed node.  Consecutive entries are equal while the pattern stays within a node,
and otherwise are joined by a compressed edge.  A pattern absent from the text returns the empty
list. -/
def IsPatternSearch {σ : Type*} [LinearOrder σ] (k : ℕ) (S pattern : List (WithBot σ))
    (trace : List (CompressedNode σ)) : Prop :=
  (pattern <:+: S →
    trace.length = (Cslib.Bioinformatics.Assembly.DeBruijn.kmers k pattern).length ∧
      (∀ pair ∈ trace.zip (Cslib.Bioinformatics.Assembly.DeBruijn.kmers k pattern),
        IsCompressedNode k S pair.1 ∧ pair.2 ∈ pair.1) ∧
      trace.IsChain (fun P Q => P = Q ∨ CompressedAdj k S P Q)) ∧
  (¬pattern <:+: S → trace = [])

/-- `preds` lists exactly the compressed predecessors of `Q`, without repetitions. -/
def IsPredecessorListing {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    (Q : CompressedNode σ) (preds : List (CompressedNode σ)) : Prop :=
  preds.Nodup ∧ ∀ P, P ∈ preds ↔ IsCompressedNode k S P ∧ CompressedAdj k S P Q

/-- **Compressed de Bruijn graph construction and search from an FM-index** (Beller--Ohlebusch,
Algorithms 1--4).  For every finite ordered nonempty alphabet there are computable algorithms which:

* from `k` and `bwt text` alone, construct one implicit record for every node of the canonical
  compressed de Bruijn graph of `withSentinel text` in `O(n log sigma)` work;
* from that FM-index and those records, construct the exact explicit node and edge lists in
  `O(N log sigma)` work, where `N` is the number of explicit edges;
* search every sentinel-free pattern of length at least `k`, returning the canonical compressed node
  that contains each consecutive `k`-mer exactly when the pattern occurs in the text; and
* enumerate exactly the predecessors of any returned or otherwise supplied compressed node, giving
  the backward graph traversal supported by the implicit representation.

The hypotheses `1 ≤ k < |withSentinel text|` are the nondegenerate order range used by the source.
Separators between component strings can be distinct symbols of `σ`; `withSentinel` adds the unique
least end sentinel.  The work bounds use a single positive constant for all orders and texts over
the fixed alphabet.

Source: T. Beller and E. Ohlebusch, "A representation of a compressed de Bruijn graph for pan-genome
analysis that enables search", *Algorithms for Molecular Biology* 11 (2016), article 20: Algorithm 1
and the paragraph after it; Algorithm 2 and its amortized analysis (`O(n log sigma)`); Algorithm 3
and its analysis (`O(N log sigma)`); and Algorithm 4 (pattern search and graph traversal). -/
public theorem_wanted compressedDeBruijn_from_fmIndex {σ : Type*}
    [LinearOrder σ] [Fintype σ] [Primcodable σ] [Nonempty σ] :
    ∃ (buildImplicit : FMInput σ → List ImplicitRecord × ℕ)
      (buildExplicit : IndexedInput σ → ExplicitGraph σ × ℕ)
      (search : SearchInput σ → List (CompressedNode σ))
      (predecessors : TraverseInput σ → List (CompressedNode σ))
      (C : ℕ),
      Computable buildImplicit ∧ Computable buildExplicit ∧
      Computable search ∧ Computable predecessors ∧ 0 < C ∧
      ∀ (k : ℕ) (source : List σ),
        let input : FMInput σ := (k, bwt source)
        let text := withSentinel source
        let implicitRun := buildImplicit input
        let G := implicitRun.1
        let indexed : IndexedInput σ := (input, G)
        let explicitRun := buildExplicit indexed
        1 ≤ k → k < text.length →
          IsImplicitRepresentation k text G ∧
          implicitRun.2 ≤
            C * text.length * Nat.log 2 (Fintype.card σ + 1) ∧
          IsExplicitRepresentation k text explicitRun.1 ∧
          explicitRun.2 ≤
            C * explicitRun.1.2.length * Nat.log 2 (Fintype.card σ + 1) ∧
          (∀ pattern : List σ, k ≤ pattern.length →
            IsPatternSearch k text (pattern.map fun c => (c : WithBot σ))
              (search (indexed, pattern))) ∧
          ∀ Q : CompressedNode σ, IsCompressedNode k text Q →
            IsPredecessorListing k text Q (predecessors (indexed, Q))

end WantedExt.Biology.ComputationalBiology.CompressedDeBruijnFMIndexWanted
