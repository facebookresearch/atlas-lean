/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.NNIConnectivityTreeBased

/-! # Tests for the two-leaf cross-tier counterexample -/

@[expose] public section

open Domains.Biology.Phylogenetics.UnrootedNetwork

-- Both chords occur in the network and neither occurs in its specified support path.
example : twoLeafDiamond.graph.Adj 1 3 ∧ twoLeafDiamond.graph.Adj 2 4 ∧
    ¬ (SimpleGraph.pathGraph 6).Adj 1 3 ∧ ¬ (SimpleGraph.pathGraph 6).Adj 2 4 := by
  unfold twoLeafDiamond
  decide

-- A legal NNI on the diamond: on (x,a,b,d), exchange xa and bd for xb and ad.
-- The resulting network is the diamond with the two interior vertices a,b exchanged.
example : IsNNI twoLeafDiamond twoLeafDiamond := by
  let p : Fin 4 ↪ Fin 6 :=
    ⟨fun i => if i = 3 then 4 else ⟨i.val, by omega⟩, by decide⟩
  refine ⟨p, Equiv.swap 1 2, ?_⟩
  unfold twoLeafDiamond
  decide

-- Zero moves really do join a network to itself (unlike the two different tiers).
example : Joined singleEdge singleEdge :=
  ⟨singleEdge, .refl, SimpleGraph.Iso.refl, fun _ => rfl⟩
