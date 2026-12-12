/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmallBiasLinearImage

open MathlibExt.Complexity.SmallBias Finset
open scoped BigOperators

open Convexity Matrix
open scoped Matrix

-- Zero input bias gives exactly balanced output parities up to the promised weight.
example {m n k : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (μ : StdSimplex ℝ (Fin m → ZMod 2))
    (hH : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k → (∑ j ∈ S, H.col j) ≠ 0)
    (hμ : ∀ a : Fin m → ZMod 2, a ≠ 0 →
      |∑ y, μ.weights y * (if y ⬝ᵥ a = 0 then (1 : ℝ) else -1)| ≤ 0)
    (S : Finset (Fin n)) (hne : S.Nonempty) (hk : S.card ≤ k) :
    (∑ y, μ.weights y * (if (∑ j ∈ S, (y ᵥ* H) j) = 0 then (1 : ℝ) else -1)) = 0 :=
  abs_nonpos_iff.mp (smallBias_linear_image H μ hH hμ S hne hk)
