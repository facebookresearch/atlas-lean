/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Uniformly continuous dissipation of a lower-bounded energy -/

@[expose] public section

open Set Filter
open scoped Topology

namespace EnergyDissipation

/-- Let a real energy `H` be continuous on the forward half-line, differentiable at positive
times with derivative `h`, and bounded below there. If `h ≤ -D` at positive times for a
nonnegative uniformly continuous function `D` on the half-line, then `D(t) → 0`.
Sources: Barbălat's lemma; see Farkas and Wegner, *Variations on Barbălat's lemma* (2016).
The one-sided energy inequality version is derived here by the mean value theorem. -/
theorem tendsto_zero {H h D : ℝ → ℝ} (hc : ContinuousOn H (Ici 0))
    (hh : ∀ t, 0 < t → HasDerivAt H (h t) t) (hb : BddBelow (H '' Ici 0))
    (hn : ∀ t ∈ Ici 0, 0 ≤ D t) (hdec : ∀ t, 0 < t → h t ≤ -D t)
    (hD : UniformContinuousOn D (Ici 0)) : Tendsto D atTop (𝓝 0) := by
  have hdiff : DifferentiableOn ℝ H (interior (Ici 0)) := by
    rw [interior_Ici]; exact fun t ht => (hh t ht).differentiableAt.differentiableWithinAt
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hc hdiff (fun t ht => by
    rw [interior_Ici] at ht
    rw [(hh t ht).deriv]
    exact (hdec t ht).trans (neg_nonpos.mpr (hn t ht.le)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hclose⟩ := Metric.uniformContinuousOn_iff.mp hD (ε / 2) (by linarith)
  let δ := η / 2
  have hδ : 0 < δ := half_pos hη
  let L := sInf (H '' Ici 0)
  have hi : L < L + ε / 2 * δ := lt_add_of_pos_right _ (mul_pos (half_pos hε) hδ)
  obtain ⟨_, ⟨T, hT, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt
    (show (H '' Ici 0).Nonempty from ⟨_, ⟨0, le_rfl, rfl⟩⟩) hi
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht₀ : 0 ≤ t := le_trans hT ht
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (hn t ht₀)]
  by_contra! hbad
  have hseg : ContinuousOn H (Icc t (t + δ)) := hc.mono fun _ hx => ht₀.trans hx.1
  obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope H h (lt_add_of_pos_right t hδ) hseg
    (fun s hs => hh s (ht₀.trans_lt hs.1))
  have hdist : dist s t < η := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
    dsimp [δ] at hs
    linarith [hs.2]
  have hd := hclose s (ht₀.trans hs.1.le) t ht₀ hdist
  rw [Real.dist_eq, abs_lt] at hd
  have hder : h s ≤ -(ε / 2) := by linarith only [hdec s (ht₀.trans_lt hs.1), hd.1, hbad]
  rw [add_sub_cancel_left] at hsl
  have hlower := csInf_le hb (show H (t + δ) ∈ H '' Ici 0 from ⟨t + δ, add_nonneg ht₀ hδ.le, rfl⟩)
  have hupper := hanti hT ht₀ ht
  have he := (eq_div_iff hδ.ne').mp hsl
  dsimp [L] at hnear
  linarith only [hlower, hupper, hnear, he, mul_le_mul_of_nonneg_right hder hδ.le]

end EnergyDissipation
