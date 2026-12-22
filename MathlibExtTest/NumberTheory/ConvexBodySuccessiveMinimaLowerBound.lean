/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConvexBodySuccessiveMinimaLowerBound

#print axioms MetaMathlibExt.convex_body_volume_mul_successive_minima_ge_cross_polytope_bound

open MetaMathlibExt Matrix in
open scoped Pointwise in
/-- The defining equation of the minimum is usable under an ordinary import. -/
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (K : Set (Fin n → ℝ)) (i : Fin n) :
    convexLatticeSuccessiveMinimum A K i = sInf {t : ℝ | 0 < t ∧
      i.val + 1 ≤ Module.finrank ℝ (Submodule.span ℝ
        {w : Fin n → ℝ | ∃ z : Fin n → ℤ, (fun j ↦ (z j : ℝ)) = w ∧ A *ᵥ w ∈ t • K})} := by
  simp only [convexLatticeSuccessiveMinimum]
