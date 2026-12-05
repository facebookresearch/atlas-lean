/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.AmariBump

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Amari's stability criterion for bump widths

At an equilibrium width, the sign of the kernel determines the sign of the product of a nearby
width displacement and the interface residual.

Source: S. Amari, "Dynamics of pattern formation in lateral-inhibition type neural fields",
Biol. Cybern. 27 (1977) 77–87.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.AmariBumpWidthStability
open WantedExt.Biology.Neuroscience.AmariBumpWanted

open MeasureTheory
open scoped Topology

/-- **Amari's stability criterion for bump widths** (Amari 1977). Let `w` be continuous, even and
integrable, and let `a* > 0` satisfy `W(a*) + s = h`. If `w(a*) < 0`, there is `δ > 0` such that
every width `a` with `0 < |a - a*| < δ` has `(a - a*) (W(a) + s - h) < 0`, so the interface
equation moves `a` towards `a*`; if `w(a*) > 0`, there is `δ > 0` such that every such `a` has
`(a - a*) (W(a) + s - h) > 0`, so it moves `a` away from `a*`.

Source: S. Amari, "Dynamics of pattern formation in lateral-inhibition type neural fields",
Biol. Cybern. 27 (1977) 77–87. -/
public theorem width_stability {w : ℝ → ℝ} (hw : IsKernel w) {h s a₀ : ℝ} (ha₀ : 0 < a₀)
    (hbump : kernelPrimitive w a₀ + s = h) :
    (w a₀ < 0 → ∃ δ > 0, ∀ a, 0 < |a - a₀| → |a - a₀| < δ →
        (a - a₀) * (kernelPrimitive w a + s - h) < 0) ∧
      (0 < w a₀ → ∃ δ > 0, ∀ a, 0 < |a - a₀| → |a - a₀| < δ →
        0 < (a - a₀) * (kernelPrimitive w a + s - h))
    := by
  classical
  let q := Function.update
    (fun a => (kernelPrimitive w a - kernelPrimitive w a₀) / (a - a₀)) a₀ (w a₀)
  have hd : HasDerivAt (kernelPrimitive w) (w a₀) a₀ :=
    (hw.continuous.integral_hasStrictDerivAt 0 a₀).hasDerivAt
  have hq : ContinuousAt q a₀ := hd.continuousAt_div
  have hq₀ : q a₀ = w a₀ := by simp [q]
  have hprod (a : ℝ) (ha : 0 < |a - a₀|) :
      (a - a₀) * (kernelPrimitive w a + s - h) = (a - a₀) ^ 2 * q a := by
    have hsub : a - a₀ ≠ 0 := abs_pos.mp ha
    have hne : a ≠ a₀ := sub_ne_zero.mp hsub
    dsimp only [q]
    rw [Function.update_of_ne hne, ← hbump, pow_two, mul_assoc, mul_div_cancel₀ _ hsub]
    ring
  constructor
  · intro hneg
    have hevent : ∀ᶠ a in 𝓝 a₀, q a < 0 :=
      hq.eventually (gt_mem_nhds (hq₀.trans_lt hneg))
    rcases Metric.eventually_nhds_iff.mp hevent with ⟨δ, hδ, hlocal⟩
    refine ⟨min δ a₀, lt_min hδ ha₀, fun a ha hdist => ?_⟩
    rw [hprod a ha]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (abs_pos.mp ha))
      (hlocal (by simpa only [Real.dist_eq] using hdist.trans_le (min_le_left δ a₀)))
  · intro hpos
    have hevent : ∀ᶠ a in 𝓝 a₀, 0 < q a :=
      hq.eventually (lt_mem_nhds (hpos.trans_eq hq₀.symm))
    rcases Metric.eventually_nhds_iff.mp hevent with ⟨δ, hδ, hlocal⟩
    refine ⟨min δ a₀, lt_min hδ ha₀, fun a ha hdist => ?_⟩
    rw [hprod a ha]
    exact mul_pos (sq_pos_of_ne_zero (abs_pos.mp ha))
      (hlocal (by simpa only [Real.dist_eq] using hdist.trans_le (min_le_left δ a₀)))

end Domains.Biology.Neuroscience.AmariBumpWidthStability
