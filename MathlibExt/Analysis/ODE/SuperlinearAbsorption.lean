/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform entry time from superlinear scalar dissipation -/

@[expose] public section

namespace Real

open Set

/-- Suppose `q > 1`, `c > 0`, `1 ≤ L`, and `x` has derivative `v` within `[s,∞)` at each
point of that half-line. If `v(t) ≤ -c*x(t)^q` whenever `t ≥ s` and `x(t) ≥ L`, then
`x(t) ≤ L` for all `t ≥ s + 1/((q-1)c)`, independently of `x(s)`.
Sources: derived here by reciprocal-power comparison, extending the autonomous comparison
in Anderson, Joshi and Deshpande, arXiv:2010.13290v3, Proposition A.1. -/
theorem le_of_superlinear_dissipation {x v : ℝ → ℝ} {s L c q : ℝ}
    (hq : 1 < q) (hc : 0 < c) (hL : 1 ≤ L)
    (hx : ∀ r ≥ s, HasDerivWithinAt x (v r) (Ici s) r)
    (hv : ∀ r ≥ s, L ≤ x r → v r ≤ -c * x r ^ q)
    {t : ℝ} (ht : s + 1 / ((q - 1) * c) ≤ t) : x t ≤ L := by
  have hrate : 0 < (q - 1) * c := mul_pos (sub_pos.mpr hq) hc
  have hst : s < t := by linarith [one_div_pos.mpr hrate]
  by_cases hhit : ∃ r ∈ Icc s t, x r ≤ L
  · obtain ⟨r, hr, hxr⟩ := hhit
    refine image_le_of_deriv_right_lt_deriv_boundary (f' := v) (B := fun _ => L)
      (B' := fun _ => 0) (fun u hu => (hx u (hr.1.trans hu.1)).continuousWithinAt.mono
        (fun _ h => hr.1.trans h.1))
      (fun u hu => (hx u (hr.1.trans hu.1)).mono (Ici_subset_Ici.mpr (hr.1.trans hu.1)))
      hxr (fun u => hasDerivAt_const u L) ?_ ⟨hr.2, le_rfl⟩
    intro u hu heq
    have h := hv u (hr.1.trans hu.1) heq.ge
    rw [heq] at h
    exact h.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc)
      (rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL) q))
  · have hlarge (r : ℝ) (hr : r ∈ Icc s t) : L < x r :=
      lt_of_not_ge fun h => hhit ⟨r, hr, h⟩
    have hpos (r : ℝ) (hr : r ∈ Icc s t) : 0 < x r :=
      (lt_of_lt_of_le zero_lt_one hL).trans (hlarge r hr)
    let u := fun r => x r ^ (1 - q)
    let w := fun r => v r * (1 - q) * x r ^ (-q)
    have hu (r : ℝ) (hr : r ∈ Icc s t) : HasDerivWithinAt u (w r) (Ici s) r := by
      simpa only [u, w, show 1 - q - 1 = -q by ring] using
        (hx r hr.1).rpow_const (p := 1 - q) (Or.inl (hpos r hr).ne')
    have hbound (r : ℝ) (hr : r ∈ Icc s t) : (q - 1) * c ≤ w r := by
      have he := mul_le_mul_of_nonpos_right (hv r hr.1 (hlarge r hr).le)
        (show 1 - q ≤ 0 by linarith)
      have h := mul_le_mul_of_nonneg_right he (rpow_pos_of_pos (hpos r hr) (-q)).le
      have hprod : x r ^ q * x r ^ (-q) = 1 := by
        rw [← rpow_add (hpos r hr), add_neg_cancel, rpow_zero]
      calc (q - 1) * c = (q - 1) * c * (x r ^ q * x r ^ (-q)) := by rw [hprod, mul_one]
           _ = (-c * x r ^ q) * (1 - q) * x r ^ (-q) := by ring
           _ ≤ _ := h
    have htwo (r : ℝ) (hr : r ∈ interior (Icc s t)) : HasDerivAt u (w r) r := by
      rw [interior_Icc] at hr
      exact (hu r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Ici_mem_nhds hr.1)
    have hdiff := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv
      (fun r hr => (hu r hr).continuousWithinAt.mono (fun _ h => h.1))
      (fun r hr => (htwo r hr).differentiableAt.differentiableWithinAt)
      (C := (q - 1) * c) (fun r hr => by
        rw [(htwo r hr).deriv]
        exact hbound r (interior_subset hr))
      s ⟨le_rfl, hst.le⟩ t ⟨hst.le, le_rfl⟩ hst.le
    have htime := (div_le_iff₀ hrate).1 (show 1 / ((q - 1) * c) ≤ t - s by linarith)
    have hus : 0 < u s := rpow_pos_of_pos (hpos s ⟨le_rfl, hst.le⟩) _
    have hut : u t ≤ 1 := rpow_le_one_of_one_le_of_nonpos
      (hL.trans (hlarge t ⟨hst.le, le_rfl⟩).le) (by linarith)
    nlinarith

end Real
