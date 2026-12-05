/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.Barbalat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # Barbălat's lemma for the derivative of a convergent function -/

open Filter Set Real
open scoped Topology

-- `F t = 1 - e^{-t} → 1` has derivative `e^{-t}`, which is `1`-Lipschitz on `[0, ∞)`; the lemma
-- gives `e^{-t} → 0`.
example : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝 0) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => 1 - exp (-t)) (exp (-t)) t := fun t => by
    simpa using (HasDerivAt.exp (hasDerivAt_id t).neg).const_sub 1
  have hF : Tendsto (fun t : ℝ => 1 - exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
  have hL : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → |exp (-t) - exp (-s)| ≤ 1 * |t - s| := by
    intro s t hs ht
    have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => exp (-x)) (f' := fun x => -exp (-x))
      (fun x _ => by simpa using (HasDerivAt.exp (hasDerivAt_id x).neg).hasDerivWithinAt)
      (fun x hx => by
        rw [norm_neg, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.2 (by linarith [mem_Ici.1 hx]))
      (mem_Ici.2 hs) (mem_Ici.2 ht)
    simpa [Real.norm_eq_abs] using this
  exact MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitz hF (fun t _ => hd t) zero_le_one hL
