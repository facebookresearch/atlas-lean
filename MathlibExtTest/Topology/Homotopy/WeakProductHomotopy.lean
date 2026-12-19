/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.WeakProductHomotopy
import Mathlib.Tactic

noncomputable section
open Set Function Filter Topology HomotopyGroup WeakProduct

-- Equality on all coordinates detects equality in the weak product, even for uncountable ι.
example {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)]
    (b : ∀ i, X i) (k : ℕ) (a c : π_ (k + 1) (RestrictedProduct X (fun i ↦ {b i}) cofinite)
      (origin X b)) (h : ∀ i, mapOfEq (projection X b i) (projection_origin X b i) a =
      mapOfEq (projection X b i) (projection_origin X b i) c) : a = c := by
  obtain ⟨e, he⟩ := coordinates X b k
  apply e.injective; apply RestrictedProduct.ext; intro i; rw [he, he, h]

end
