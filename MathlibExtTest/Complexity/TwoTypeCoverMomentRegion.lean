/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoTypeCoverMomentRegion
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Verify both moments from the survival probabilities at every integer horizon.
example (a b : ℝ) (pa : 0<a) (pb : 0<b) (idle : a+b<1) :
    let S := fun n : ℕ => (1-a)^n+(1-b)^n-(1-(a+b))^n
    (∑' n,S n)=1/a+1/b-1/(a+b) ∧ (∑' n : ℕ,((n:ℝ)+1)*S n)=1/a^2+1/b^2-1/(a+b)^2 := by
  intro S
  have moments (x : ℝ) (px : 0<x) (hx : x<1) :
      HasSum (fun n : ℕ => (1-x)^n) (1/x) ∧ HasSum (fun n : ℕ => ((n:ℝ)+1)*(1-x)^n) (1/x^2) := by
    have norm : ‖1-x‖<1 := by rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hx)]; linarith
    refine ⟨?_,?_⟩
    · simpa [one_div] using hasSum_geometric_of_norm_lt_one norm
    · simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := 1-x) norm
  have A := moments a pa (by linarith); have B := moments b pb (by linarith)
  have C := moments (a+b) (add_pos pa pb) idle
  refine ⟨((A.1.add B.1).sub C.1).tsum_eq,?_⟩
  convert ((A.2.add B.2).sub C.2).tsum_eq using 2 with n; dsimp [S]; ring
