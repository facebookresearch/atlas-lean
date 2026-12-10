/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.PrandtlRankineHugoniot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Normal-shock checks

Compression of a diatomic gas at upstream Mach two places the critical speed
strictly between the flow speeds, makes the downstream flow subsonic, and has
compression below six with strong-shock limit six. Reversing that jump gives a
positive expansion solution on the same Hugoniot adiabat. A monatomic gas at
upstream Mach two has compression below four and strong-shock limit four.
-/

open Filter Topology

namespace PhyslibExtTest.FluidDynamics.PrandtlRankineHugoniot

example :
    (3 / 4 : ℝ) < Real.sqrt (3 / 2) ∧ Real.sqrt (3 / 2) < 2 ∧
    |(3 / 4 : ℝ)| / Real.sqrt (27 / 16) < 1 ∧
    (1 < (8 / 3 : ℝ) ∧ (8 / 3 : ℝ) < 6) ∧
    Tendsto (fun q : ℝ => (q + 1 / 6) / (q / 6 + 1)) atTop (𝓝 6) := by
  have hs : Real.sqrt (3 / 2) ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h := PhyslibExt.Physics.prandtl_rankine_hugoniot_adiabat
    (7 / 5) 1 1 2 (5 / 7) (5 / 7) (8 / 3) (3 / 4) (45 / 14) (135 / 112)
    (Real.sqrt (3 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [FluidDynamics.PerfectGasPorts.IsNormalShockJump])
    (by norm_num) (Real.sqrt_pos.2 (by norm_num))
    (by rw [hs]; norm_num) (by rw [hs]; norm_num)
  have hm := h.2.1 (by norm_num)
  have hb := h.2.2.2.1 (by norm_num)
  have hl := h.2.2.2.2.1
  have hsix := h.2.2.2.2.2.1 rfl
  rw [hsix] at hb hl
  norm_num only at hm
  norm_num at hl
  have hbBounds : 1 < (8 / 3 : ℝ) ∧ (8 / 3 : ℝ) < 6 := by
    simpa only [div_one] using hb
  have hsub : |(3 / 4 : ℝ)| / Real.sqrt (27 / 16) < 1 := by
    simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] using hm.2.2
  refine ⟨hm.2.1, hm.1, hsub, hbBounds, ?_⟩
  convert hl using 1
  ext q
  ring

example :
    ¬1 < |(3 / 4 : ℝ)| / Real.sqrt (27 / 16) ∧
    (3 / 4 : ℝ) < Real.sqrt (3 / 2) ∧ Real.sqrt (3 / 2) < 2 ∧
    ((2 / 9 : ℝ) + 1 / 6) / ((2 / 9) / 6 + 1) = 3 / 8 := by
  have hs : Real.sqrt (3 / 2) ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h := PhyslibExt.Physics.prandtl_rankine_hugoniot_adiabat
    (7 / 5) 1 (8 / 3) (3 / 4) (45 / 14) (135 / 112) 1 2 (5 / 7) (5 / 7)
    (Real.sqrt (3 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [FluidDynamics.PerfectGasPorts.IsNormalShockJump])
    (by norm_num) (Real.sqrt_pos.2 (by norm_num))
    (by rw [hs]; norm_num) (by rw [hs]; norm_num)
  have hprod := h.1.2
  have hH := h.2.2.1.2
  have hspos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.2 (by norm_num)
  have ha : 0 < Real.sqrt (27 / 16) := Real.sqrt_pos.2 (by norm_num)
  have haSq : Real.sqrt (27 / 16) ^ 2 = (27 / 16 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), not_lt, div_le_one ha]
    nlinarith only [haSq, ha]
  · nlinarith only [hprod, hspos]
  · nlinarith only [hprod, hspos]
  · convert hH.symm using 1 <;> norm_num

example :
    (16 / 7 : ℝ) < 4 ∧
    Tendsto (fun q : ℝ => (q + 1 / 4) / (q / 4 + 1)) atTop (𝓝 4) := by
  have hs : Real.sqrt (7 / 4) ^ 2 = (7 / 4 : ℝ) := Real.sq_sqrt (by norm_num)
  have h := PhyslibExt.Physics.prandtl_rankine_hugoniot_adiabat
    (5 / 3) 1 1 2 (3 / 5) (3 / 5) (16 / 7) (7 / 8) (57 / 20) (399 / 320)
    (Real.sqrt (7 / 4)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [FluidDynamics.PerfectGasPorts.IsNormalShockJump])
    (by norm_num) (Real.sqrt_pos.2 (by norm_num))
    (by rw [hs]; norm_num) (by rw [hs]; norm_num)
  have hb := h.2.2.2.1 (by norm_num)
  have hl := h.2.2.2.2.1
  have hfour := h.2.2.2.2.2.2 rfl
  rw [hfour] at hb hl
  norm_num at hl
  have hbUpper : (16 / 7 : ℝ) < 4 := by simpa only [div_one] using hb.2
  refine ⟨hbUpper, ?_⟩
  convert hl using 1
  ext q
  ring

end PhyslibExtTest.FluidDynamics.PrandtlRankineHugoniot
