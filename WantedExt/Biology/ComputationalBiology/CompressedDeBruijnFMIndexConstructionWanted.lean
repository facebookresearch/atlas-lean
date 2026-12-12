/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction

/-!
# FM-index construction of a compressed de Bruijn graph

Beller and Ohlebusch construct the implicit compressed de Bruijn graph directly from the wavelet
tree of the Burrows--Wheeler transform. Algorithms 1--2 enumerate at most `2n` backward-extension
intervals and take `O(n log σ)` time. Algorithm 3 adds the explicit occurrence-ordered adjacency
lists in `O(N log σ)` time for `N` compressed-graph edges, with `N ≤ n`. The implicit graph and the
FM-index then support exact pattern search (Algorithm 4) and backward graph traversal.

`CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction` supplies the exact output
specifications and a closed FM-index query language. The algorithm programs never receive the raw
BWT; its evaluator derives both each result and its cost from the primitive queries actually
executed.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms for Molecular Biology 11 (2016), 20,
Algorithms 1--4 and Lemmas 1--4, <https://doi.org/10.1186/s13015-016-0083-7>; and the authors'
correction to Algorithm 2, *Erratum to: A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms for Molecular Biology 11 (2016), 28,
<https://doi.org/10.1186/s13015-016-0090-8>.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.CompressedDeBruijnFMIndexConstructionWanted

open Cslib.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction
open Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex
open Cslib.Bioinformatics.Indexing

/-- **Compressed de Bruijn graph construction and search from an FM-index** (Beller--Ohlebusch,
Algorithms 1--4). For every finite linearly ordered alphabet, there are implementations and a
uniform positive constant `C` with the following properties. For every text `t` and order `k ≥ 1`,
write `S = t$`, let `L = bwt t` be its Burrows--Wheeler transform, and let `σ` include the unique
sentinel.

1. Algorithms 1--2 construct from the wavelet-tree/FM-index representation of `L` exactly one
   suffix-array record `(len, lb, size, suffixLb)` for every compressed de Bruijn node of `S`. They
   generate at most `2 |S|` backward-extension intervals and use at most
   `C |S| log₂(max 2 σ)` indexed operations.
2. Algorithm 3 constructs the exact explicit graph: its occurrence lists are increasing, its
   occurrence-ordered adjacency lists induce a walk spelling `S`, and every compressed node occurs
   exactly once. If `N` is the number of adjacency-list entries, then `N ≤ |S|` and the additional
   construction uses at most `C max(1,N) log₂(max 2 σ)` indexed operations.
3. Algorithm 4 returns `none` exactly when a pattern `P` of length at least `k` is absent from
   `S`; otherwise it returns a valid compressed-graph path whose labels contain `P`. Its
   evaluator-derived cost is at most `C (|P| + 2ℓ) log₂(max 2 σ)`, where `ℓ` is the number of `Ψ`
   pairs used by the search.
4. From every implicit node, the FM-index returns exactly its duplicate-free predecessor list, so
   the implicit representation supports backward graph traversal.

The small-input `max 1 N` and `max 2 σ` normalizations do not change the source's asymptotic
`O(N log σ)` and `O(n log σ)` bounds. -/
public theorem_wanted compressedDeBruijn_from_fmIndex
    {α : Type*} [Fintype α] [LinearOrder α] :
    ∃ A : FMCompressedDeBruijnAlgorithms α, ∃ C : ℕ, 0 < C ∧
      ∀ (t : List α) (k : ℕ), 1 ≤ k →
        let S := BWT.withSentinel t
        let L := BWT.bwt t
        let implicit := FMIndexProgram.run L (A.constructImplicit k)
        IsImplicitRepresentation k S implicit.ret.records ∧
          implicit.ret.rightMaxBits = rightMaxBits k S ∧
          implicit.ret.records.length ≤ S.length ∧
          implicit.ret.generatedIntervals ≤ 2 * S.length ∧
          implicit.time ≤ C * S.length * alphabetLog α ∧
          let explicit := FMIndexProgram.run L
            (A.constructExplicit k implicit.ret.records)
          IsExplicitRepresentation k S explicit.ret ∧
            explicitEdgeCount explicit.ret ≤ S.length ∧
            explicit.time ≤ C * max 1 (explicitEdgeCount explicit.ret) * alphabetLog α ∧
            (∀ P : List α, k ≤ P.length →
              let found := FMIndexProgram.run L (A.search k implicit.ret.records P)
              IsPatternSearchResult k S implicit.ret.records (P.map (↑)) found.ret.path ∧
                found.time ≤ C * (P.length + 2 * found.ret.psiPairs) * alphabetLog α) ∧
            ∀ id, ValidRecordId implicit.ret.records id →
              let previous := FMIndexProgram.run L (A.predecessors k implicit.ret.records id)
              IsPredecessorResult k S implicit.ret.records id previous.ret

end WantedExt.Biology.ComputationalBiology.CompressedDeBruijnFMIndexConstructionWanted
