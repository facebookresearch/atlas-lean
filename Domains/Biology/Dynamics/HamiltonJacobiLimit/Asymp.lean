/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotics in the scaling parameter `K = k + 2`

Draft. Elementary limits used to choose the parameters of the proof.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology

namespace Asymp

/-- The scaling parameter as a real number. -/
noncomputable abbrev KK (k : ℕ) : ℝ := ((k + 2 : ℕ) : ℝ)

theorem KK_pos (k : ℕ) : 0 < KK k := by unfold KK; positivity

theorem one_lt_KK (k : ℕ) : 1 < KK k := by
  unfold KK; push_cast; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]

theorem tendsto_KK : Tendsto KK atTop atTop := by
  unfold KK
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)

theorem tendsto_log_KK : Tendsto (fun k => Real.log (KK k)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_KK

theorem tendsto_rpow_KK {e : ℝ} (he : 0 < e) : Tendsto (fun k => KK k ^ e) atTop atTop :=
  (tendsto_rpow_atTop he).comp tendsto_KK

theorem tendsto_rpow_neg_KK {e : ℝ} (he : 0 < e) : Tendsto (fun k => KK k ^ (-e)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop he).comp tendsto_KK

theorem tendsto_log_mul_rpow_neg_KK {e : ℝ} (he : 0 < e) :
    Tendsto (fun k => Real.log (KK k) * KK k ^ (-e)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero
  refine (h.comp tendsto_KK).congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp]
  rw [Real.rpow_neg (KK_pos k).le, div_eq_mul_inv]

theorem tendsto_inv_rpow_KK {e : ℝ} (he : 0 < e) :
    Tendsto (fun k => 1 / KK k ^ e) atTop (𝓝 0) := by
  have := (tendsto_rpow_KK he).inv_tendsto_atTop
  refine this.congr' (Eventually.of_forall fun k => ?_)
  simp [one_div]

end Asymp

end WantedExt.Biology.HamiltonJacobiLimitWanted
