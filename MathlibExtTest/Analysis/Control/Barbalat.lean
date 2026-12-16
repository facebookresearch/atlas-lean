/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.Barbalat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Tests for Barbălat's lemma

* The integral form needs uniform continuity only on the nonnegative half-line.
* The derivative form: `F(t) = 1 - e^{-t} → 1` has the `1`-Lipschitz derivative `e^{-t}` on
  `[0, ∞)`, so `e^{-t} → 0`.
-/

open Filter Set Real
open scoped NNReal Topology

-- The function jumps at zero, but its restriction to the nonnegative half-line is constant.
example : Tendsto (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) atTop (𝓝 0) := by
  let f (x : ℝ) : ℝ := if x < 0 then 1 else 0
  have hf₀ (x : ℝ) (hx : 0 ≤ x) : f x = 0 := by simp [f, not_lt_of_ge hx]
  have hf : UniformContinuousOn f (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨1, zero_lt_one, fun x hx y hy _ => ?_⟩
    simpa [hf₀ x hx, hf₀ y hy] using hε
  have hlim : Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) atTop (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    symm
    calc
      (∫ s in (0 : ℝ)..t, f s) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        exact hf₀ s hs.1
      _ = 0 := by simp
  exact MetaMathlibExt.tendsto_zero_of_uniformContinuousOn_Ici_of_integral_tendsto hf hlim

-- `F t = 1 - e^{-t} → 1` has derivative `e^{-t}`, which is `1`-Lipschitz on `[0, ∞)`.
example : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝 0) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => 1 - exp (-t)) (exp (-t)) t := fun t => by
    simpa using (HasDerivAt.exp (hasDerivAt_id t).neg).const_sub 1
  have hF : Tendsto (fun t : ℝ => 1 - exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
  have hL : LipschitzOnWith 1 (fun t : ℝ => exp (-t)) (Ici 0) :=
    (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := fun x => -exp (-x))
      (fun x _ => by simpa using (HasDerivAt.exp (hasDerivAt_id x).neg).hasDerivWithinAt)
      (fun x hx => by
        rw [nnNorm_neg, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
          abs_of_pos (exp_pos _), NNReal.coe_one]
        exact exp_le_one_iff.2 (by linarith [mem_Ici.1 hx]))
  exact MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith hF (fun t _ => hd t) hL
