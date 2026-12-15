/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMWVRHardness

/-!
# Tests for the reduction from VERTEX COVER to minimum weighted vertex removal

On the path `0 - 1` on three vertices (pair bits `[false, true, false]`), the fragment matrix has
the rows `[0, 0, -]` and `[0, 1, -]`: SNPs `0` and `1` are adjacent in its compass graph with
weight `1 - 1 = 0`, SNP `2` is isolated, and removing one SNP suffices.
-/

@[expose] public section

namespace DomainsTest.HaplotypeCompassGraphMWVRHardness

open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
open Cslib.Complexity.Karp Cslib.Complexity.Karp.VertexCoverFragments

/-- The path matrix. -/
abbrev pathMatrix := matrixOf (3, fragRows 3 [false, true, false], 1)

example : (compassGraph pathMatrix).Adj 0 1 :=
  (compassGraph_fragMatrix 1 3 _ (by decide)).2 ⟨by decide, by decide⟩

example : ¬ (compassGraph pathMatrix).Adj 0 2 := fun h =>
  absurd ((compassGraph_fragMatrix 1 3 _ (by decide)).1 h).2 (by decide)

example : weight pathMatrix 0 1 = 0 := weight_fragMatrix 1 3 _ (by decide)

example : majorityPhase pathMatrix 1 0 = none := majorityPhase_fragMatrix 1 3 _ (by decide)

-- Removing SNP `0` covers the only compass edge, at cost `1`.
example : IsMWVRFeasible pathMatrix (fun t : Fin 3 => (List.replicate 3 1).getD t 0) 1 :=
  (isMWVRFeasible_fragMatrix_iff 1 3 _ (by decide)).2
    ⟨{0}, by decide, fun t u h => by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      simp only [toGraph] at h
      revert h
      fin_cases t <;> fin_cases u <;> decide⟩

-- Undecodable strings are no-instances.
example : mwvrDec [] = false := mwvrDec_nil

end DomainsTest.HaplotypeCompassGraphMWVRHardness
