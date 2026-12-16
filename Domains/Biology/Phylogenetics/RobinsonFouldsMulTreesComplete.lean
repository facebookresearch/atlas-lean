/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMulTreesMemNP
public import Domains.Biology.Phylogenetics.RobinsonFouldsMarkerEmitRun
public import CSLibExt.Computability.Complexity.Karp.ExactCoverBy3SetsComplete

/-! # NP-completeness of Robinson–Foulds distance between mul-trees -/

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

/-- Deciding whether the generalized Robinson–Foulds distance between two finite unrooted
mul-trees with matching label multiplicities is at most an integer threshold is NP-complete.
The generalized distance minimizes ordinary RF distance over consistent full differentiations,
which preserve the two underlying trees. Trees need not be binary, and internal vertices of any
degree, including two, are allowed. The source states the result for mul-trees whose internal
vertices all have degree at least three; it does not prove the case with internal vertices of degree
two. Labels are represented by natural numbers, and the explicit vertex-label and edge lists give
unbounded finite inputs.

Source: R. Chaudhary, J. G. Burleigh and D. Fernández-Baca,
"Inferring species trees from incongruent multi-copy gene trees using the Robinson-Foulds
distance", Algorithms for Molecular Biology 8 (2013), 28, section "Mul-trees and RF distance",
Theorem 1 and Additional file 1, https://doi.org/10.1186/1748-7188-8-28. -/
public theorem mulTreeRFDec_npComplete :
  Cslib.Complexity.NPComplete mulTreeRFDec := by
  have hRed : Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets.exactCoverBy3SetsDec mulTreeRFDec :=
    ⟨UnitMarker.markerReduce, UnitMarker.isPolyTime_markerReduce, fun x =>
      Bool.eq_iff_iff.mpr (UnitMarker.markerReduce_correct x).symm⟩
  exact ⟨mulTreeRFDec_mem_NP, Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.Karp.exactCoverBy3SetsDec_npHard hRed⟩

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
