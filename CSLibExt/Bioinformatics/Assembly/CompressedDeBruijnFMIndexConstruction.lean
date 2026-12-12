/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijn
public import CSLibExt.Bioinformatics.Indexing.BWT
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log

/-!
# FM-index construction interface for compressed de Bruijn graphs

This module gives a precise interface for the construction and query theorem of Beller and
Ohlebusch (2016). It reuses the compressed de Bruijn nodes and adjacency relation from
`CompressedDeBruijn` and the suffix-array records and bit-vector index from
`CompressedDeBruijnIndex`.

An implicit graph is exactly one `NodeRecord` for every compressed node. An explicit graph stores
one labelled node for every compressed node, the increasing occurrence list of its label, the
occurrence-ordered successor list, and a walk that spells the indexed string. Pattern search returns
a path of implicit node identifiers exactly when the pattern occurs, and predecessor queries expose
the backward traversal supported by the FM-index.

`FMIndexProgram` is a closed program over a small set of FM-index primitives. An algorithm chooses
its program before the evaluator receives the BWT; the program can inspect the index only through
primitive query results. The evaluator derives the returned `TimeM.time` from the queries actually
executed, so an implementation cannot supply a free-standing operation count. The theorem in
`WantedExt.Biology.ComputationalBiology.CompressedDeBruijnFMIndexConstructionWanted` asks for one
such implementation and one uniform constant satisfying the source's construction and query bounds.

## Reference

* T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome
  analysis that enables search*, Algorithms for Molecular Biology 11 (2016), 20, Lemmas 1--4 and
  Algorithms 1--4, <https://doi.org/10.1186/s13015-016-0083-7>.
* T. Beller and E. Ohlebusch, *Erratum to: A representation of a compressed de Bruijn graph for
  pan-genome analysis that enables search*, Algorithms for Molecular Biology 11 (2016), 28,
  correction to Algorithm 2, <https://doi.org/10.1186/s13015-016-0090-8>.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Assembly.CompressedDeBruijn
open Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex
open Cslib.Bioinformatics.Indexing

universe u v

/-- Primitive queries available to a closed FM-index program. There is deliberately no query that
returns the whole index or performs backward search for an entire pattern: a program must expose
its indexed work one primitive at a time. -/
inductive FMIndexQuery (α : Type u) : Type u where
  /-- Read the number of BWT rows. Index metadata is free in this cost model. -/
  | length
  /-- Read one last-column symbol. -/
  | symbol (row : ℕ)
  /-- Count occurrences of a symbol before a row. -/
  | rank (c : WithBot α) (row : ℕ)
  /-- Count last-column symbols lexicographically smaller than `c`. -/
  | countLess (c : WithBot α)
  /-- Backward-extend a half-open suffix-array interval by one symbol. -/
  | backwardExtend (c : WithBot α) (interval : ℕ × ℕ)
  /-- Apply the last-to-first row map. -/
  | lf (row : ℕ)
  /-- Apply the inverse of the last-to-first row map. -/
  | psi (row : ℕ)
  /-- List the distinct last-column symbols in a half-open interval. -/
  | intervalSymbols (interval : ℕ × ℕ)

/-- Tagged results of primitive FM-index queries. The tag makes ill-typed uses explicit in the
program's continuation while keeping the query language universe-polymorphic. -/
inductive FMIndexAnswer (α : Type u) : Type u where
  /-- A natural-number answer. -/
  | natural (value : ℕ)
  /-- A possibly out-of-range last-column lookup. -/
  | symbol (value : Option (WithBot α))
  /-- A half-open suffix-array interval. -/
  | interval (value : ℕ × ℕ)
  /-- Distinct symbols reported for an interval. -/
  | symbols (value : List (WithBot α))

/-- A closed, branching FM-index query program. `pure` can use only values already in lexical
scope; `query` is the sole way to observe the BWT that `run` will later receive. Consequently an
algorithm chosen uniformly for all texts cannot compute a text-dependent answer and merely report
zero work. -/
inductive FMIndexProgram (α : Type u) (β : Type v) : Type (max (u + 1) (v + 1)) where
  /-- Finish with a value computed from the program's inputs and earlier answers. -/
  | pure (value : β)
  /-- Execute one primitive query and continue from its tagged answer. -/
  | query (operation : FMIndexQuery α)
      (next : FMIndexAnswer α → FMIndexProgram α β)

/-- The logarithmic wavelet-tree factor for an alphabet `α` plus the unique sentinel. The maximum
with two gives the conventional positive small-alphabet normalization. -/
def alphabetLog (α : Type*) [Fintype α] : ℕ :=
  Nat.log2 (max 2 (Fintype.card α + 1))

namespace FMIndexProgram

/-- The inverse LF row on a total list model: the first row mapped to `row`, or zero if there is no
such row. On an actual BWT the LF map is a permutation, so the preimage is unique. -/
def psiRow {α : Type u} [LinearOrder α] (L : List (WithBot α)) (row : ℕ) : ℕ :=
  ((List.range L.length).filter fun r => decide (BWT.lf L r = row)).headD 0

/-- Distinct symbols in a half-open BWT interval, in first-occurrence order. -/
def symbolsInInterval {α : Type u} [LinearOrder α] (L : List (WithBot α))
    (interval : ℕ × ℕ) : List (WithBot α) :=
  ((L.drop interval.1).take (interval.2 - interval.1)).eraseDups

/-- The exact result of one primitive query against a concrete last column. -/
def evalQuery {α : Type u} [LinearOrder α] (L : List (WithBot α)) :
    FMIndexQuery α → FMIndexAnswer α
  | .length => .natural L.length
  | .symbol row => .symbol L[row]?
  | .rank c row => .natural (BWT.rank L c row)
  | .countLess c => .natural (BWT.countLess L c)
  | .backwardExtend c interval =>
      let base := BWT.countLess L c
      .interval (base + BWT.rank L c interval.1, base + BWT.rank L c interval.2)
  | .lf row => .natural (BWT.lf L row)
  | .psi row => .natural (psiRow L row)
  | .intervalSymbols interval => .symbols (symbolsInInterval L interval)

/-- Cost of an executed primitive query. Length metadata is free. Every rank, access, LF, Ψ, or
backward-extension query costs one logarithmic wavelet-tree operation. Listing interval symbols
costs one such operation per distinct extension, with one operation for an empty interval. -/
def queryCost {α : Type u} [Fintype α] [LinearOrder α] (L : List (WithBot α))
    (operation : FMIndexQuery α) : ℕ :=
  match operation with
  | .length => 0
  | .intervalSymbols interval =>
      max 1 (symbolsInInterval L interval).length * alphabetLog α
  | _ => alphabetLog α

/-- Execute a closed program against `L`. Its return value and `TimeM.time` are both derived by this
recursion; the program has no operation-count field to choose independently. -/
def run {α : Type u} {β : Type v} [Fintype α] [LinearOrder α]
    (L : List (WithBot α)) : FMIndexProgram α β → TimeM ℕ β
  | .pure value => ⟨value, 0⟩
  | .query operation next =>
      let result := evalQuery L operation
      let rest := run L (next result)
      ⟨rest.ret, queryCost L operation + rest.time⟩

end FMIndexProgram

/-- Output of Algorithms 1--2: the implicit records and the number of backward-extension intervals
produced by `getIntervals`. The source's amortized analysis bounds the latter by `2n`. -/
structure ImplicitConstructionOutput where
  /-- One suffix-array record per compressed node. -/
  records : List NodeRecord
  /-- The boundary bits of the right-maximal `k`-mer intervals. -/
  rightMaxBits : List Bool
  /-- The number of generated backward-extension intervals. -/
  generatedIntervals : ℕ
deriving DecidableEq, Repr

/-- The node string represented by `(len, lb, size, suffixLb)`: the first `len` letters of
the suffix in the first row `lb` of its suffix-array interval. For a correct node record this is its
compressed node label. -/
def recordString {α : Type*} [LinearOrder α] (S : List α) (r : NodeRecord) : List α :=
  (rowSuffix S r.lb).take r.len

/-- The empty record used only for out-of-range total lookups. Correctness predicates separately
require every identifier they use to be in range. -/
def emptyRecord : NodeRecord where
  len := 0
  lb := 0
  size := 0
  suffixLb := 0

/-- Total lookup of an implicit node identifier. -/
def recordAt (records : List NodeRecord) (id : ℕ) : NodeRecord :=
  records.getD id emptyRecord

/-- Whether `id` names an implicit node record. -/
def ValidRecordId (records : List NodeRecord) (id : ℕ) : Prop :=
  id < records.length

/-- An exact implicit representation of the compressed de Bruijn graph: the list is duplicate-free
and contains precisely the suffix-array record of the label of every compressed node. -/
def IsImplicitRepresentation {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (records : List NodeRecord) : Prop :=
  records.Nodup ∧ ∀ r, r ∈ records ↔
    ∃ P : List (List α), IsCompressedNode k S P ∧ r = nodeRecord k S (DeBruijn.spell P)

/-- Two labels are adjacent exactly when they label adjacent nodes of the compressed de Bruijn
graph. -/
def LabelsAdjacent {α : Type*} [DecidableEq α] (k : ℕ) (S u v : List α) : Prop :=
  ∃ P Q : List (List α), IsCompressedNode k S P ∧ IsCompressedNode k S Q ∧
    DeBruijn.spell P = u ∧ DeBruijn.spell Q = v ∧ CompressedAdj k S P Q

/-- Two implicit records are adjacent when their represented strings label adjacent compressed
nodes. -/
def RecordsAdjacent {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (a b : NodeRecord) : Prop :=
  LabelsAdjacent k S (recordString S a) (recordString S b)

/-- Spell a path of strings that overlap in `overlap` letters: keep the first string and drop the
overlap from every subsequent string. -/
def spellLabels {α : Type*} (overlap : ℕ) : List (List α) → List α
  | [] => []
  | w :: ws => w ++ ws.flatMap fun v => v.drop overlap

/-- The represented labels of a path of implicit node identifiers. -/
def recordPathLabels {α : Type*} [LinearOrder α] (S : List α) (records : List NodeRecord)
    (ids : List ℕ) : List (List α) :=
  ids.map fun id => recordString S (recordAt records id)

/-- The string spelled by a path of implicit node identifiers in an order-`k` compressed de Bruijn
graph. -/
def spellRecordPath {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (records : List NodeRecord) (ids : List ℕ) : List α :=
  spellLabels (k - 1) (recordPathLabels S records ids)

/-- A nonempty, in-range path through the implicit compressed graph. -/
def IsRecordPath {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (records : List NodeRecord) (ids : List ℕ) : Prop :=
  ids ≠ [] ∧ (∀ id ∈ ids, ValidRecordId records id) ∧
    ids.IsChain fun i j => RecordsAdjacent k S (recordAt records i) (recordAt records j)

/-- Correct output of Algorithm 4. `none` is returned exactly when the pattern is absent. A
successful result is a compressed-graph path whose represented string contains the pattern. -/
def IsPatternSearchResult {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (records : List NodeRecord) (pattern : List α) (result : Option (List ℕ)) : Prop :=
  (result.isSome ↔ pattern <:+: S) ∧
    ∀ ids, result = some ids → IsRecordPath k S records ids ∧
      pattern <:+: spellRecordPath k S records ids

/-- Correct backward traversal from an implicit node: the duplicate-free result contains exactly
the identifiers of its predecessor nodes. -/
def IsPredecessorResult {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (records : List NodeRecord) (id : ℕ) (result : List ℕ) : Prop :=
  ValidRecordId records id ∧ result.Nodup ∧ ∀ j, j ∈ result ↔
    ValidRecordId records j ∧
      RecordsAdjacent k S (recordAt records j) (recordAt records id)

/-- One node of the explicit representation: its label, increasing occurrence list, and the
occurrence-ordered identifiers of its successors. -/
structure ExplicitNode (α : Type*) where
  /-- The compressed node label. -/
  label : List α
  /-- The zero-based occurrences of the label in the indexed string. -/
  positions : List ℕ
  /-- The successor selected after each corresponding visit. -/
  successors : List ℕ
deriving DecidableEq, Repr

/-- The explicit compressed graph together with the node walk that spells the indexed string. -/
structure ExplicitGraph (α : Type*) where
  /-- Nodes, indexed by their position in this list. -/
  nodes : List (ExplicitNode α)
  /-- The occurrence walk through the nodes. -/
  walk : List ℕ
deriving DecidableEq, Repr

/-- The empty explicit node used only for out-of-range total lookups. -/
def emptyExplicitNode {α : Type*} : ExplicitNode α where
  label := []
  positions := []
  successors := []

/-- Total lookup of an explicit node identifier. -/
def explicitNodeAt {α : Type*} (G : ExplicitGraph α) (id : ℕ) : ExplicitNode α :=
  G.nodes.getD id emptyExplicitNode

/-- Successors encountered after visits to `id` in a walk, in visit order. -/
def nextVisits (walk : List ℕ) (id : ℕ) : List ℕ :=
  ((walk.zip walk.tail).filter fun e => decide (e.1 = id)).map Prod.snd

/-- The string spelled by the explicit graph's walk. -/
def spellExplicitWalk {α : Type*} (k : ℕ) (G : ExplicitGraph α) : List α :=
  spellLabels (k - 1) (G.walk.map fun id => (explicitNodeAt G id).label)

/-- The number `N` of explicit adjacency-list entries, i.e. compressed-graph edges with their
occurrence multiplicity. -/
def explicitEdgeCount {α : Type*} (G : ExplicitGraph α) : ℕ :=
  (G.nodes.map fun v => v.successors.length).sum

/-- Exact explicit representation of the compressed graph. Every compressed node occurs once; its
position list is the canonical increasing occurrence list; its adjacency list is complete and is
ordered by visits in the walk; and that walk follows compressed edges and spells `S`. -/
def IsExplicitRepresentation {α : Type*} [LinearOrder α] (k : ℕ) (S : List α)
    (G : ExplicitGraph α) : Prop :=
  (G.nodes.map ExplicitNode.label).Nodup ∧
    (∀ id ∈ G.walk, id < G.nodes.length) ∧
    G.walk.IsChain (fun i j =>
      LabelsAdjacent k S (explicitNodeAt G i).label (explicitNodeAt G j).label) ∧
    spellExplicitWalk k G = S ∧
    (∀ id, id < G.nodes.length →
      ∃ P : List (List α), IsCompressedNode k S P ∧
        (explicitNodeAt G id).label = DeBruijn.spell P ∧
        (explicitNodeAt G id).positions = occurrences (DeBruijn.spell P) S ∧
        (explicitNodeAt G id).successors = nextVisits G.walk id ∧
        ∀ j, j ∈ (explicitNodeAt G id).successors ↔
          j < G.nodes.length ∧ LabelsAdjacent k S (explicitNodeAt G id).label
            (explicitNodeAt G j).label) ∧
    ∀ P : List (List α), IsCompressedNode k S P →
      ∃ id, id < G.nodes.length ∧ (explicitNodeAt G id).label = DeBruijn.spell P

/-- Search output, including the number of `Ψ` pairs used while locating the first node. The source
counts `|pattern|` backward-search operations and twice this many `Ψ` operations. -/
structure PatternSearchOutput where
  /-- The nodes corresponding to the pattern, or `none` when it is absent. -/
  path : Option (List ℕ)
  /-- The source's `ℓ`, the number of pairs of `Ψ` computations. -/
  psiPairs : ℕ
deriving DecidableEq, Repr

/-- The four algorithms used by the theorem. Each field returns a closed query program rather than
a value with a caller-supplied cost. The program does not receive the raw BWT; only
`FMIndexProgram.run` receives it and derives the result and cost from the executed primitive
queries. -/
structure FMCompressedDeBruijnAlgorithms (α : Type u) where
  /-- Build the implicit graph by querying the wavelet-tree representation of the BWT. -/
  constructImplicit : ℕ → FMIndexProgram α ImplicitConstructionOutput
  /-- Build the explicit graph from FM-index queries and the implicit records. -/
  constructExplicit : ℕ → List NodeRecord → FMIndexProgram α (ExplicitGraph (WithBot α))
  /-- Search the implicit graph for a pattern. -/
  search : ℕ → List NodeRecord → List α → FMIndexProgram α PatternSearchOutput
  /-- Traverse one step backwards from an implicit node. -/
  predecessors : ℕ → List NodeRecord → ℕ → FMIndexProgram α (List ℕ)

end Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction
