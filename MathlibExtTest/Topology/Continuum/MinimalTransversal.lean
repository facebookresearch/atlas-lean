/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Continuum.MinimalTransversal

/-! # An empty family distinguishes compact from compact connected transversals -/

open Set

example {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A] (a : A) :
    ∃ k ⊆ ({a} : Set A), k = ∅ := by
  obtain ⟨k, hk, hm⟩ := IsCompact.exists_minimal_meeting_closed (fun i : Empty => nomatch i)
    (fun i => nomatch i) (isCompact_singleton (x := a)) (fun i => nomatch i)
  exact ⟨k, hk, subset_empty_iff.mp (hm.2 ⟨isCompact_empty, fun i => nomatch i⟩ (empty_subset _))⟩

example {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A] (a : A) :
    ∃ k ⊆ ({a} : Set A), k.Nonempty := by
  obtain ⟨k, hk, hm⟩ := IsCompact.exists_minimal_connected_meeting_closed
    (fun i : Empty => nomatch i) (fun i => nomatch i) (isCompact_singleton (x := a))
    isConnected_singleton (fun i => nomatch i)
  exact ⟨k, hk, hm.1.2.1.nonempty⟩
