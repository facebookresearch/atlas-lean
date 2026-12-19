/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.WeakProductSupport
import Mathlib.Tactic

noncomputable section
open Set Function Filter Topology WeakProduct

-- Compactness of the source gives one support bound for a whole family, not just each point.
example {P ι : Type*} [TopologicalSpace P] [CompactSpace P] (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)] (b : ∀ i, X i)
    (f : C(P, RestrictedProduct X (fun i ↦ {b i}) cofinite)) :
    ∃ s : Finset ι, ∀ p i, i ∉ s → f p i = b i := by
  classical
  let h := compact_support X b (range f) (isCompact_range f.continuous)
  refine ⟨h.toFinset, fun p i hi ↦ ?_⟩
  by_contra bad; exact hi (h.mem_toFinset.mpr ⟨f p, mem_range_self p, bad⟩)

end
