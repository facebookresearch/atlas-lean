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

/-!
# Searchable compressed de Bruijn graph data from a BWT

Beller and Ohlebusch represent a node of a compressed de Bruijn graph by the four integers
`(len, lb, size, suffix_lb)`, convert those records to explicit node data, search a pattern through
the FM-index, and traverse predecessor edges from the nodes hit by the search.

The existing proved modules define the canonical compressed graph, prove its branching
characterization and the bit-vector interval test, and verify ordinary node records. This target
adds precise specifications for the data and queries that remain:

* the source's stop-node convention for the implicit record;
* explicit nodes with label length, occurrence positions and adjacency visits, preserving edge
  multiplicity and text order, plus the start-node identifier;
* the exact node-visit identifier list returned when searching a pattern; and
* exact predecessor enumeration by node identifier.

This target deliberately covers one text terminated by the unique least sentinel supplied by
`BWT.withSentinel`. It does not model a collection of genomes or separator symbols: allowing a
separator as an ordinary letter would incorrectly retain `k`-mers that cross it. The identifiers
below are the source's one-based rank-derived identifiers for the single-text case.

The source's `O(n log sigma)`, `O(N log sigma)` and `O((m + ell) log sigma)` runtime bounds are also
not stated here. They require concrete wavelet-tree, rank/select, LF and `Psi` programs with a
step-derived cost; an unconstrained natural-number "work" field would make those bounds vacuous.
The result below is the exact functional and representational target, not a runtime theorem.

Source: T. Beller and E. Ohlebusch, "A representation of a compressed de Bruijn graph for pan-genome
analysis that enables search", *Algorithms for Molecular Biology* 11 (2016), article 20, the
implicit representation and Algorithms 2--4, <https://doi.org/10.1186/s13015-016-0083-7>.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.CompressedDeBruijnFMIndexWanted

open Cslib.Algorithms.Lean.StringMatching (occurrences)
open Cslib.Bioinformatics.Assembly.CompressedDeBruijn
open Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex
open Cslib.Bioinformatics.Assembly.DeBruijn (kmers spell)
open Cslib.Bioinformatics.Indexing.BWT
open Cslib.Bioinformatics.Indexing.SuffixArraySearch (saSearch)

local instance {σ : Type*} [Primcodable σ] : Primcodable (WithBot σ) :=
  inferInstanceAs (Primcodable (Option σ))

def nodeRecordPrimcodableEquiv : NodeRecord ≃ ℕ × ℕ × ℕ × ℕ where
  toFun R := (R.len, R.lb, R.size, R.suffixLb)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv R := by cases R; rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

local instance : Primcodable NodeRecord :=
  Primcodable.ofEquiv (ℕ × ℕ × ℕ × ℕ) nodeRecordPrimcodableEquiv

/-- A node of the compressed de Bruijn graph: a maximal chain of `k`-mers. -/
abbrev CompressedNode (σ : Type*) := List (List (WithBot σ))

/-- An explicit node `(len, posList, adjList)`: its label length, zero-based occurrence positions,
and the target identifiers of its outgoing edge visits, in text order and with multiplicity. -/
abbrev ExplicitNode := ℕ × List ℕ × List ℕ

/-- The explicit graph: nodes in identifier order and the identifiers of the start nodes. For the
single terminated text formalized here, the start-node list has one entry. -/
abbrev ExplicitGraph := List ExplicitNode × List ℕ

/-- Input available to the implicit construction: the order `k` and the BWT stored by the
FM-index. -/
abbrev FMInput (σ : Type*) := ℕ × List (WithBot σ)

/-- Input available after the implicit construction: the FM-index input and its node records. -/
abbrev IndexedInput (σ : Type*) := FMInput σ × List NodeRecord

/-- Input to pattern search: the indexed graph and a sentinel-free pattern. -/
abbrev SearchInput (σ : Type*) := IndexedInput σ × List σ

/-- Input to one backward graph traversal step: the indexed graph and a node identifier. -/
abbrev TraverseInput (σ : Type*) := IndexedInput σ × ℕ

/-- The source's implicit record of a compressed node label `omega`, in zero-based coordinates.
Ordinary nodes store the suffix-array interval of the length-`k` suffix in `suffixLb`. The unique
stop node, whose label ends in the least sentinel, instead stores row `0`, the row of that sentinel.
-/
def sourceNodeRecord {σ : Type*} [LinearOrder σ] (k : ℕ) (S omega : List (WithBot σ)) :
    NodeRecord :=
  let interval := saSearch S omega
  let suffix := omega.drop (omega.length - k)
  { len := omega.length
    lb := interval.1
    size := interval.2 - interval.1
    suffixLb := if omega.getLast? = some (⊥ : WithBot σ) then 0 else (saSearch S suffix).1 }

/-- The right-maximal `k`-mers, whose source identifiers form the first contiguous block. -/
def rightBoundaryKmers {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List σ) :
    Finset (List σ) :=
  (nodes k S).filter fun x => decide (IsRightMaximal S x)

/-- The non-right-maximal `k`-mers immediately preceding a left-maximal `k`-mer. Their source
identifiers form the second contiguous block. This is the set called `V₂` in the source. -/
def splitBoundaryKmers {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List σ) :
    Finset (List σ) :=
  (nodes k S).filter fun x => decide (
    ¬IsRightMaximal S x ∧ ∃ y ∈ nodes k S, Adj k S x y ∧ IsLeftMaximal S y)

/-- The source's one-based, rank-derived identifier of a canonical compressed node in the
single-text case. Right-maximal suffix `k`-mers come first in suffix-array order, then the `V₂`
boundary `k`-mers in suffix-array order. The unique stop node comes last. This is the extensional
form of the source's `rank₁(Bᵣ, ·)` and `rank₁(Bₗ, ·)` formulas. -/
def sourceNodeId {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    (P : CompressedNode σ) : ℕ :=
  let x := P.getLast?.getD []
  let right := rightBoundaryKmers k S
  let split := splitBoundaryKmers k S
  if (spell P).getLast? = some (⊥ : WithBot σ) then
    right.card + split.card + 1
  else if IsRightMaximal S x then
    1 + (right.filter fun u => (saSearch S u).1 < (saSearch S x).1).card
  else
    right.card + 1 +
      (split.filter fun u => (saSearch S u).1 < (saSearch S x).1).card

/-- The equivalence `e` says that `G` stores every canonical compressed node in the exact
one-based, rank-derived identifier order used by the source. -/
def IdentifiesNodes {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    (G : List NodeRecord) (e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P}) :
    Prop :=
  ∀ i, G.get i = sourceNodeRecord k S (spell (e i).1) ∧
    sourceNodeId k S (e i).1 = i.val + 1

/-- `G` stores one source record per canonical compressed node in exact source identifier order. -/
def IsImplicitRepresentation {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    (G : List NodeRecord) : Prop :=
  ∃ e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P},
    IdentifiesNodes k S G e

/-- The index of the compressed node containing `w`, if `w` belongs to one. -/
def ownerIndex {σ : Type*} [LinearOrder σ] {k : ℕ} {S : List (WithBot σ)}
    {G : List NodeRecord} (e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P})
    (w : List (WithBot σ)) : Option (Fin G.length) :=
  (List.finRange G.length).find? fun i => decide (w ∈ (e i).1)

/-- The source's one-based identifier of the compressed node containing `w`, if there is one. -/
def ownerId {σ : Type*} [LinearOrder σ] {k : ℕ} {S : List (WithBot σ)}
    {G : List NodeRecord} (e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P})
    (w : List (WithBot σ)) : Option ℕ :=
  (ownerIndex e w).map fun i => i.val + 1

/-- The target identifiers of the boundary edges leaving node `i`, one per left-to-right visit of
such an edge in `S`. A transition related by `Merges` is internal to a compressed node; every other
transition is an edge, including a self-loop whose endpoints have the same compressed-node ID. -/
def edgeVisits {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    {G : List NodeRecord} (e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P})
    (i : Fin G.length) : List ℕ :=
  (List.range (S.length - k)).filterMap fun p =>
    let fromKmer := (S.drop p).take k
    let toKmer := (S.drop (p + 1)).take k
    match ownerIndex e fromKmer, ownerIndex e toKmer with
    | some fromIndex, some toIndex =>
      if fromIndex = i ∧ ¬Merges k S fromKmer toKmer then some (toIndex.val + 1) else none
    | _, _ => none

/-- The source-format explicit data of node `i`: label length, all occurrence positions of the
label, and all outgoing edge visits with multiplicity and text order. -/
def expectedExplicitNode {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    {G : List NodeRecord} (e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P})
    (i : Fin G.length) : ExplicitNode :=
  let P := (e i).1
  ((spell P).length, occurrences (spell P) S, edgeVisits k S e i)

/-- The source-format start-node list for one text: the identifier of the compressed node containing
the first `k`-mer. -/
def expectedStartNodes {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    {G : List NodeRecord} (e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P}) :
    List ℕ :=
  (ownerId e (S.take k)).toList

/-- `E` is the source-format explicit graph of `S`: its node list uses the same identifier order as
`G`, and each node has the exact label length, occurrence list and multiplicity-preserving adjacency
visits. -/
def IsExplicitRepresentation {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    (G : List NodeRecord) (E : ExplicitGraph) : Prop :=
  ∃ e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P},
    IdentifiesNodes k S G e ∧ E.1.length = G.length ∧
      (∀ i : Fin G.length, E.1[i.val]? = some (expectedExplicitNode k S e i)) ∧
      E.2 = expectedStartNodes k S e

/-- Consecutive returned node identifiers follow an edge of the canonical compressed graph,
including the possibility of a self-loop. -/
def IdStep {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    {G : List NodeRecord} (e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P})
    (a b : ℕ) : Prop :=
  ∃ ia ib : Fin G.length, a = ia.val + 1 ∧ b = ib.val + 1 ∧
    CompressedAdj k S (e ia).1 (e ib).1

/-- The source-format node-visit list for consecutive `k`-mers. The first `k`-mer contributes its
owner. A later `k`-mer contributes its owner exactly when its transition is not an internal `Merges`
step. Thus repeated identifiers are retained for genuine self-loop visits but not while a pattern
continues inside one compressed node. -/
def nodeVisitIds {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    {G : List NodeRecord} (e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P}) :
    List (List (WithBot σ)) → List ℕ
  | [] => []
  | first :: rest =>
      (ownerId e first).toList ++ ((first :: rest).zip rest).filterMap fun pair =>
        if Merges k S pair.1 pair.2 then none else ownerId e pair.2

/-- Correctness of a pattern search. When `pattern` occurs, `ids` is exactly the source-format
list of compressed-node visits: it starts with the owner of the first `k`-mer and adds an identifier
exactly when a consecutive transition crosses a compressed-node boundary. Adjacent identifiers
therefore follow compressed edges; a genuine self-loop retains a repeated identifier. A pattern
absent from the text returns the empty list. -/
def IsPatternSearch {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    (G : List NodeRecord) (pattern : List (WithBot σ)) (ids : List ℕ) : Prop :=
  ∃ e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P},
    IdentifiesNodes k S G e ∧
      (pattern <:+: S →
        (∀ w ∈ kmers k pattern, (ownerId e w).isSome) ∧
        ids = nodeVisitIds k S e (kmers k pattern) ∧ ids.IsChain (IdStep k S e)) ∧
      (¬pattern <:+: S → ids = [])

/-- `preds` lists exactly, without repetition, the identifiers of the compressed predecessors of
node identifier `q`. -/
def IsPredecessorListing {σ : Type*} [LinearOrder σ] (k : ℕ) (S : List (WithBot σ))
    (G : List NodeRecord) (q : ℕ) (preds : List ℕ) : Prop :=
  ∃ (e : Fin G.length ≃ {P : CompressedNode σ // IsCompressedNode k S P})
      (q' : Fin G.length),
    IdentifiesNodes k S G e ∧ q = q'.val + 1 ∧ preds.Nodup ∧
      ∀ p, p ∈ preds ↔ ∃ i : Fin G.length,
        p = i.val + 1 ∧ CompressedAdj k S (e i).1 (e q').1

/-- **Searchable compressed de Bruijn graph data determined by a BWT** (Beller--Ohlebusch,
implicit representation and Algorithms 2--4). For every ordered primcodable alphabet there are
computable functions which, on the BWT of a single text and an order `k`:

* enumerate the source-format implicit record of every canonical compressed node;
* convert those records to exact explicit node data, preserving occurrence positions, edge visits,
  multiplicity, text order and the start node;
* return the exact compressed-node visit identifiers of every occurring sentinel-free pattern; and
* enumerate the exact predecessors of every valid node identifier.

The formal model takes `1 ≤ k < |withSentinel source|`, so at least one `k`-mer and one transition
are present. The functions consume the BWT and records, never the original text; the statement uses
the original text only to specify correctness. Runtime bounds and multi-genome separator handling
are not part of this target, as the module documentation explains.

Source: T. Beller and E. Ohlebusch, "A representation of a compressed de Bruijn graph for pan-genome
analysis that enables search", *Algorithms for Molecular Biology* 11 (2016), article 20, the
implicit representation and Algorithms 2--4. -/
public theorem_wanted compressedDeBruijn_data_from_bwt {σ : Type*}
    [LinearOrder σ] [Primcodable σ] :
    ∃ (buildImplicit : FMInput σ → List NodeRecord)
      (buildExplicit : IndexedInput σ → ExplicitGraph)
      (search : SearchInput σ → List ℕ)
      (predecessors : TraverseInput σ → List ℕ),
      Computable buildImplicit ∧ Computable buildExplicit ∧
      Computable search ∧ Computable predecessors ∧
      ∀ (k : ℕ) (source : List σ),
        let input : FMInput σ := (k, bwt source)
        let S := withSentinel source
        let G := buildImplicit input
        let indexed : IndexedInput σ := (input, G)
        1 ≤ k → k < S.length →
          IsImplicitRepresentation k S G ∧
          IsExplicitRepresentation k S G (buildExplicit indexed) ∧
          (∀ pattern : List σ, k ≤ pattern.length →
            IsPatternSearch k S G (pattern.map fun c => (c : WithBot σ))
              (search (indexed, pattern))) ∧
          ∀ q, 1 ≤ q → q ≤ G.length →
            IsPredecessorListing k S G q (predecessors (indexed, q))

end WantedExt.Biology.ComputationalBiology.CompressedDeBruijnFMIndexWanted
