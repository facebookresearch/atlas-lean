/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DistributionalDiscrepancy

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Convexity Discrepancy

-- Zero-error protocols for a fixed joint distribution pay its full discrepancy lower bound.
example {X Y : Type*} [Fintype X] [Fintype Y] (μ : StdSimplex ℝ (X × Y)) (f : X → Y → Bool)
    (P : RandomizedProtocol X Y) {γ : ℝ} (hp : 0 < γ)
    (he : P.weights.sum (fun p w => w * distError μ p f) ≤ 0)
    (hb : ∀ (A : Finset X) (B : Finset Y), |∑ z ∈ A ×ˢ B, μ.weights z * bitSign (f z.1 z.2)| ≤ γ) :
    Real.logb 2 (1 / γ) ≤ P.cost := by
  simpa using distributional_discrepancy_bound μ f P hp (by norm_num : (0 : ℝ) < 1 / 2) he hb
