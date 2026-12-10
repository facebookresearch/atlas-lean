/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.ODE.RiccatiLifespan

/-! # Sharpness test for the scalar Riccati lifespan estimate -/

open Set

-- The model `2 / (t - 3)` attains the lifespan bound, but has no finite limit at 3.
-- Its totalized Lean value at 3 is irrelevant: continuity is required only on `[0,3)`.
private example : ∃ u v : ℝ → ℝ, u 0 < 0 ∧ ContinuousOn u (Ico 0 3) ∧
    (∀ x ∈ Ioo 0 3, HasDerivAt u (v x) x) ∧
    (∀ x ∈ Ioo 0 3, v x ≤ -(u x ^ 2) / 2) ∧ 3 - 0 = 2 / |u 0| := by
  let u : ℝ → ℝ := fun t ↦ 2 / (t - 3)
  let v : ℝ → ℝ := fun t ↦ -2 / (t - 3) ^ 2
  have hv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 3) : HasDerivAt u (v x) x := by
    have h : x - 3 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hx.2)
    simpa [u, v, div_eq_mul_inv, neg_mul] using
      (((hasDerivAt_id' x).sub_const 3).inv h).const_mul 2
  have hc : ContinuousOn u (Ico (0 : ℝ) 3) := by
    intro x hx
    exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (ne_of_lt hx.2))).continuousWithinAt
  have he (x : ℝ) (_ : x ∈ Ioo (0 : ℝ) 3) : v x ≤ -(u x ^ 2) / 2 := by
    dsimp [u, v]
    rw [div_pow]
    ring_nf
    rfl
  refine ⟨u, v, by norm_num [u], hc, hv, he, ?_⟩
  apply le_antisymm
  · exact riccati_lifespan_le_of_neg (u := u) (v := v) (by norm_num) (by norm_num [u]) hc hv he
  · norm_num [u]

-- A reversed interval needs no ordering hypothesis and imposes no differential constraints.
private example : (0 : ℝ) - 1 < 2 / |(-1 : ℝ)| := by
  apply riccati_sub_lt_of_neg (u := fun _ ↦ -1) (v := fun _ ↦ 0) (by norm_num) (by norm_num)
  · exact continuousOn_const
  · simp
  · simp
