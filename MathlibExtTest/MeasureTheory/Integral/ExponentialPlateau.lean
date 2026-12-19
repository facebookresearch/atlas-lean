/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.ExponentialPlateau
import MathlibExt.Analysis.ODE.RelativeGrowth
import MathlibExt.Analysis.ODE.LinearRelaxation
import MathlibExt.Analysis.ODE.EnergyDissipation

/-! # Checks at zero selection, equal rates, and nonzero initial displacement -/

open MeasureTheory Filter Set
open scoped Topology

example {α : Type*} [MeasurableSpace α] {μ : Measure α} {w : α → ℝ} (hw : Integrable w μ)
    (t : ℝ) : ⇑(ExponentialPlateau.tilt hw (g := fun _ => 0) measurable_const
      (Eventually.of_forall fun _ => le_rfl) t) =ᵐ[μ] w := by
  have hh : ⇑(ExponentialPlateau.tilt hw (g := fun _ => 0) measurable_const
      (Eventually.of_forall fun _ => le_rfl) t) =ᵐ[μ]
      (fun x => w x * Real.exp (-(0 : ℝ) * max t 0)) := Integrable.coeFn_toL1 _
  filter_upwards [hh] with x hx
  simpa using hx

example {u v : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u t) t) (hv : ∀ t, HasDerivAt v (v t) t)
    (hpu : ∀ t, 0 < u t) (hpv : ∀ t, 0 < v t) : u 1 / v 1 = u 0 / v 0 := by
  apply RelativeGrowth.ratio_eq_initial (r := fun _ => 1) zero_le_one
    (fun t _ => (hu t).continuousAt.continuousWithinAt)
    (fun t _ => (hv t).continuousAt.continuousWithinAt) (fun t _ => hpu t) (fun t _ => hpv t)
    (fun t _ => by simpa using hu t) (fun t _ => by simpa using hv t)

example {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (-f t) t) : Tendsto f atTop (𝓝 0) := by
  apply LinearRelaxation.tendsto_zero_of_input_tendsto_zero (d := 1) zero_lt_one
    (v := fun _ => 0) tendsto_const_nhds
  exact Eventually.of_forall fun t => by simpa using hf t
