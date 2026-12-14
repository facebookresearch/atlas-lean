/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExtTest.Analysis.ODE.ScalarStability

open MathlibExt.Analysis.ODE.ScalarStability

/-- Test 1: `f x = -x` at equilibrium `0`. -/
example :
    ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x ((fun x => -x) (x t)) t) → |x 0 - 0| < δ →
        ∀ t, 0 ≤ t → |x t - 0| ≤ C * Real.exp (-(α * t)) * |x 0 - 0| :=
  scalar_sign_decay_of_hasDerivAt (f := fun x => -x) (xstar := 0) (f' := -1)
    (by simp) (HasDerivAt.neg (hasDerivAt_id (0 : ℝ))) (by norm_num)

/-- Test 2: `f x = -2 * (x - 1)` at nonzero equilibrium `1`.
Note: the shifted field has the same derivative `-2` at the equilibrium; the
unshifted `-2 * x` does not vanish at `1`, so it is not an equilibrium there. -/
example :
    ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x ((fun x => -2 * (x - 1)) (x t)) t) → |x 0 - 1| < δ →
        ∀ t, 0 ≤ t → |x t - 1| ≤ C * Real.exp (-(α * t)) * |x 0 - 1| :=
  scalar_sign_decay_of_hasDerivAt (f := fun x => -2 * (x - 1)) (xstar := 1) (f' := -2)
    (by norm_num)
    (by
      have h := HasDerivAt.const_mul (-2)
        (HasDerivAt.sub_const (1 : ℝ) (hasDerivAt_id (1 : ℝ)))
      simpa using h)
    (by norm_num)

/-- The unit-rate trajectory from `3` tends to the equilibrium. -/
example : Filter.Tendsto (fun t : ℝ => Real.exp (-(1:ℝ) * t) * (3:ℝ)) Filter.atTop (nhds 0) :=
  hurwitz_scalar_tendsto (by norm_num)

/-- Test 3: for `f x = 2 * (x - 1)`, with derivative `2` at its equilibrium `1`, there is
`δ > 0` such that solutions defined for all `t ≥ 0` that start in `(1, 1 + δ)` reach `1 + δ`
and those that start in `(1 - δ, 1)` reach `1 - δ`. -/
example :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x ((fun x => 2 * (x - 1)) (x t)) t) →
        (x 0 ∈ Set.Ioo 1 (1 + δ) → ∃ t, 0 ≤ t ∧ 1 + δ ≤ x t) ∧
        (x 0 ∈ Set.Ioo (1 - δ) 1 → ∃ t, 0 ≤ t ∧ x t ≤ 1 - δ) :=
  scalar_escape_of_hasDerivAt (f := fun x => 2 * (x - 1)) (xstar := 1) (f' := 2)
    (by norm_num)
    (by
      have h := HasDerivAt.const_mul 2
        (HasDerivAt.sub_const (1 : ℝ) (hasDerivAt_id (1 : ℝ)))
      simpa using h)
    (by norm_num)

/-- Test 4: for `f x = x`, there is `δ > 0` such that each solution `t ↦ s * exp t` with
`0 < s < δ` satisfies `δ ≤ s * exp t` at some time `t ≥ 0`. -/
example : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ → ∃ t, 0 ≤ t ∧ δ ≤ s * Real.exp t := by
  obtain ⟨δ, hδ, hesc⟩ := scalar_escape_of_hasDerivAt (f := fun y => y) (xstar := 0) (f' := 1)
    rfl (hasDerivAt_id 0) one_pos
  refine ⟨δ, hδ, fun s hs hsδ => ?_⟩
  have hx : ∀ t, 0 ≤ t →
      HasDerivAt (fun t => s * Real.exp t) ((fun y => y) (s * Real.exp t)) t :=
    fun t _ => (Real.hasDerivAt_exp t).const_mul s
  obtain ⟨t, ht, h⟩ := (hesc (fun t => s * Real.exp t) hx).1 (by simp [hs, hsδ])
  exact ⟨t, ht, by simpa using h⟩

end MathlibExtTest.Analysis.ODE.ScalarStability
