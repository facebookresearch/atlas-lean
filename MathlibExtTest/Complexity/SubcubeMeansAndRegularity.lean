/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SubcubeMeansAndRegularity

open BooleanCube Finset
open scoped BigOperators

-- With no deviation permitted, fixed subcube means force exact Fourier cancellation.
example {n k : ℕ} (f : BoolCube n → ℝ)
    (h : ∀ J : Finset (Fin n), J.card ≤ k → ∀ z : BoolCube n,
      (𝔼 x : BoolCube n, f (fun i => if i ∈ J then z i else x i)) = 𝔼 x, f x)
    (S : Finset (Fin n)) (hs : S ≠ ∅) (hk : S.card ≤ k) : boolFourierCoeff n f S = 0 := by
  have bound := (regularity_subcube_means f k (le_refl (0 : ℝ))).2
    (fun J hj z => by simp [h J hj z]) S hs hk
  simpa using bound
