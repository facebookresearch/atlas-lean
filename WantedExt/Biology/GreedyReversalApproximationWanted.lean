/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Rearrangement.GreedyReversalGuarantee

@[expose] public section

namespace WantedExt.Biology.GreedyReversalApproximationWanted

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open Cslib.Bioinformatics.Rearrangement.GreedyReversal

/-- Every greedy run from an unsigned permutation of `1, …, n` has at most twice its unsigned
reversal distance many reversals. This includes unfinished prefixes of greedy sorting runs.

Source: J. Kececioglu and D. Sankoff, "Exact and approximation algorithms for sorting by
reversals, with application to genome rearrangement", Algorithmica 13 (1995), 180–210,
Corollary 1, doi:10.1007/BF01188586. The bound follows from Theorem 1's breakpoint bound
and the fact that a reversal removes at most two breakpoints. -/
public theorem_wanted greedyRun_length_le_two_mul_udist (n : ℕ) (π : List ℤ)
    (hπ : UValid n π) (rs : List (ℕ × ℕ)) (hrs : GreedyRun n π rs) :
    rs.length ≤ 2 * udist n π hπ

end WantedExt.Biology.GreedyReversalApproximationWanted
