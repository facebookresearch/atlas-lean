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
tree of the Burrows--Wheeler transform. Algorithm 1 builds `B_r` and `B_l` with rank support;
Algorithm 2 enumerates at most `2n` backward-extension intervals. Together they take
`O(n log (σ + 1))` time, where `σ` is the alphabet cardinality and `+1` is the sentinel.
Algorithm 3 adds the explicit occurrence-ordered adjacency lists in `O(N log (σ + 1))` time for
`N` compressed-graph edges, with
`N ≤ n`. The implicit graph, both bit vectors and the FM-index then support exact pattern search
(Algorithm 4) and backward traversal. The source does not state a separate traversal-time theorem;
the formal interface below requires the output-sensitive bound induced by its rank identifiers and
interval-listing primitives.

`CSLibExt.Bioinformatics.Assembly.CompressedDeBruijnFMIndexConstruction` supplies the exact output
specifications and a deterministic first-order word-RAM/FM-index machine. Its finite programs are
chosen before the alphabet or text. Every arithmetic, branch, memory and output action is an
executed instruction; FM-index primitives carry their wavelet-tree cost. Results, Algorithm 2's
generated intervals, executed Ψ operations and total cost are derived from concrete runs.

This statement formalizes the paper's single-sequence case `S = t$` (`d = 1`); distinct separator
occurrences and the multiple walks of the full pan-genome construction are outside its scope. The
stop record inherits `nodeRecord`'s documented final-`k`-mer `suffixLb` convention. The bound
`1 ≤ k ≤ |S|` is the necessary valid-order precondition for the graph definitions. The first
`k`-mer is a start boundary, following Algorithm 2's `S[0] := $` convention and Lemma 1's start-node
exemption.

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

universe u

/-- **Compressed de Bruijn graph construction and search from an FM-index** (Beller--Ohlebusch,
Algorithms 1--4), specialized to one input sequence. There is one finite tuple of uniform programs
and one positive constant `C` that works for every finite linearly ordered alphabet. For every text
`t` and valid order `1 ≤ k ≤ |t$|`, the programs satisfy the following properties.

1. Algorithm 1 constructs exact `B_r` and `B_l` vectors with constant-time rank tables.
   Algorithm 2 constructs one suffix-array record `(len, lb, size, suffixLb)` for every
   source compressed node, in the identifiers computed by those ranks. Algorithm 2 generates at
   most `2 |t$|` intervals, and the two runs together cost at most
   `C |t$| log₂(max 2 (σ + 1))`, where `σ` is the alphabet cardinality and `+1` is the sentinel.
2. Algorithm 3 emits the exact explicit graph without storing node-label copies. Replaying its node,
   position, successor and visit events gives occurrence lists, occurrence-ordered adjacency lists
   and a walk spelling `t$`. If `N` is the number of adjacency-list entries, then `N ≤ |t$|` and the
   run costs at most `C max(1,N) log₂(max 2 (σ + 1))`.
3. Algorithm 4 returns `none` exactly when a pattern `P` of length at least `k` is absent; otherwise
   it returns an endpoint-minimal compressed-graph path containing `P`. If `ℓ` is the number of
   letters after the pattern's `k`-suffix in its source node (zero when absent), the run executes at
   most `2(ℓ + k - 1)` Ψ operations—the extra `k - 1` covers the source's stop-node correction—and
   costs at most `C (|P| + ℓ) log₂(max 2 (σ + 1))`.
4. Using the same records, `B_r`, `B_l` and rank tables, a terminating output-sensitive run returns
   exactly the duplicate-free predecessors of every implicit node. The source states efficient
   backward traversal but no separate bound; this interface requires the bound induced by its rank
   identifiers and interval-listing primitives.

All costs count actual bounded-word machine transitions. The programs have no arbitrary Lean
function, oracle transition, self-reported count or free pure-computation constructor. -/
public theorem_wanted compressedDeBruijn_from_fmIndex :
    ∃ A : FMCompressedDeBruijnPrograms, ∃ C : ℕ, 0 < C ∧
      ∀ (α : Type u) [Fintype α] [LinearOrder α],
        ImplementsFMCompressedDeBruijn A C α

end WantedExt.Biology.ComputationalBiology.CompressedDeBruijnFMIndexConstructionWanted
