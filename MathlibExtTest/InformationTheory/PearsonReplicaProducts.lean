/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.PearsonReplicaProducts

open InformationTheory MeasureTheory Finset

-- Two equiprobable components with disjoint supports and self-overlap two.
example {X : Type*} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
    (L : Bool → X → ℝ) (pos : ∀ i x, 0 ≤ L i x) (lp : ∀ i, MemLp (L i) 2 Q)
    (norm : ∀ i, ∫ x, L i x ∂Q = 1)
    (g : ∀ i j, (∫ x, L i x * L j x ∂Q) = if i = j then 2 else 0) (n : ℕ) := by
  have h := (pearson_replica_products Q (fun _ : Bool => (1 : ℝ) / 2) L (n+1)
    (by norm_num) (by norm_num) pos lp norm).2.2
  simp only [g] at h; norm_num [pow_succ] at h; exact h
