/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.DTLReconciliationGraph

/-!
# Tests for the undated DTL reconciliation graph

Check admissible and inadmissible child placements and the numerical cost of an event sequence.
-/

@[expose] public section

namespace DTLReconciliation

-- Reject an ancestor on the transferred side; admit an incomparable target.
example : classify [false] [false] [] = none := by decide
example : classify [false] [false] [true] = some (.transfer, [false], [true]) := by decide
example : classify [] [false] [true] = some (.speciation, [false], [true]) := by decide
example : classify [] [false] [false] = some (.duplication, [], []) := by decide

example : cost (2 : ℕ) 5 3 [(([], []), .fork .duplication [] []),
    (([false], []), .loss false), (([true], []), .fork .transfer [] [true])] = 10 := by decide

end DTLReconciliation
