/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.LevelOneDisplayHypercubes

open Domains.Biology.Phylogenetics.TreeOfBlobs

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)

-- With no reticulation there is a unique switching; its range consists of just one topology.
example (h : IsEmpty N.Reticulation) : (Set.range N.displayedClusters).ncard = 1 := by
  let _ := h
  simpa using (N.maximum_displayedClusters_iff.mpr (fun _ _ _ => Subsingleton.elim _ _))

-- Unlabelled dead ends do not give a spurious empty cluster.
example (s : N.Switching) : ∅ ∉ N.displayedClusters s := fun h => Set.not_nonempty_empty h.1
