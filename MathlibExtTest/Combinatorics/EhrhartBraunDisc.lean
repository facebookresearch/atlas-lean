/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EhrhartBraunDisc
import MathlibExtTest.Combinatorics.LatticePolytopeEhrhartCounts
import Mathlib.Tactic.NormNum

/-!
# Tests for Braun's disc for Ehrhart roots

The unit interval $[0, 1] \subseteq \mathbb{R}^1$ has the Ehrhart polynomial $X + 1$, whose root
$-1$ lies on the boundary of Braun's disc for $d = 1$: $|-1 + 1/2| = 1/2 = 1 \cdot (1 - 1/2)$.
-/

namespace MathlibExtTest.Combinatorics.EhrhartBraunDisc

open MetaMathlibExt Polynomial
open MathlibExtTest.Combinatorics.LatticePolytopeEhrhartCounts

public noncomputable section

/-- Braun's bound for the root `-1` of the Ehrhart polynomial `X + 1` of the unit interval. -/
example : ‖(-1 : ℂ) + (1 / 2 : ℝ)‖ ≤ ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1 / 2) :=
  ehrhart_roots_in_braun_disc ({0, 1} : Finset (Fin 1 → ℤ)) (X + 1)
    isFullDimensional_latticePolytope_zero_one ehrhartCounts_zero_one (-1) (by simp)

/-- The bound is attained in dimension one. -/
example : ‖(-1 : ℂ) + (1 / 2 : ℝ)‖ = ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1 / 2) := by
  have h : (-1 : ℂ) + ((1 / 2 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  norm_num

end

end MathlibExtTest.Combinatorics.EhrhartBraunDisc
