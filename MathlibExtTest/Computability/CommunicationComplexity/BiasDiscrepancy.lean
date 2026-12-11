/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.BiasDiscrepancy

open MathlibExt.Computability.CommunicationComplexity

open Convexity Discrepancy

-- A monochromatic finite set has discrepancy at least its mass, for either sign.
example {X Y : Type*} (μ : StdSimplex ℝ (X × Y)) (g : X → Y → Bool) (S : Finset (X × Y))
    (b : Bool) (hm : ∀ z ∈ S, g z.1 z.2 = b) :
    (∑ z ∈ S, μ.weights z) ≤ |∑ z ∈ S, μ.weights z * bitSign (g z.1 z.2)| := by
  have h := discrepancy_ge_of_biased μ g S b 0
  simp only [sub_zero, one_mul, mul_zero] at h
  exact h (le_of_eq (Finset.sum_congr rfl fun z hz => by simp [hm z hz]))
