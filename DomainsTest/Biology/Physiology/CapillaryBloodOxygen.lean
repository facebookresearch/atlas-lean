/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.CapillaryBloodOxygen
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Capillary blood oxygen equation of an alveolated acinus: tests

When the air-side pressure equals the mixed venous pressure, the blood that stays at that pressure
is a trajectory of the law, for any parameters and any saturation function, inside or outside the
restrictions of `capillary_blood_oxygen_model`. Blood that does not start at the mixed venous
pressure is not. With unit parameters and zero saturation, which meet every hypothesis of
`capillary_blood_oxygen_model`, its value is `IsCapillaryBloodOxygenTrajectory`.
-/

namespace DomainsTest.Biology.Physiology.CapillaryBloodOxygen

open WantedExt.Biology.CapillaryBloodOxygenWanted

-- The blood staying at the mixed venous pressure, when the air-side pressure equals it.
lemma isCapillaryBloodOxygenTrajectory_const (Vb σ Hb τh ρ φ SA KcPrime κ Pv tT : ℝ)
    (S : ℝ → ℝ) :
    IsCapillaryBloodOxygenTrajectory Vb σ Hb τh ρ φ SA KcPrime κ Pv tT S (fun _ _ => Pv)
      (fun _ _ => Pv) := by
  intro n
  refine ⟨rfl, fun t _ => ⟨?_, ?_⟩⟩
  · simp only [sub_self, mul_zero]
    exact hasDerivWithinAt_const t _ Pv
  · simp only [sub_self, mul_zero]
    exact hasDerivWithinAt_const t _ _

-- Outside the restrictions: zero parameters and a negative mixed venous pressure.
example : IsCapillaryBloodOxygenTrajectory 0 0 0 0 0 0 0 0 0 (-1) 1 (fun P => P) (fun _ _ => -1)
    (fun _ _ => -1) :=
  isCapillaryBloodOxygenTrajectory_const 0 0 0 0 0 0 0 0 0 (-1) 1 (fun P => P)

-- Blood that does not start at the mixed venous pressure is not a trajectory.
example (Vb σ Hb τh ρ φ SA KcPrime κ Pv tT : ℝ) (S : ℝ → ℝ) (PA : ℕ → ℝ → ℝ) :
    ¬ IsCapillaryBloodOxygenTrajectory Vb σ Hb τh ρ φ SA KcPrime κ Pv tT S PA
      (fun _ _ => Pv + 1) := by
  intro h
  have h0 : Pv + 1 = Pv := (h 0).1
  linarith

-- With unit parameters and zero saturation, every hypothesis holds, and the value is the law.
example :
    (capillary_blood_oxygen_model 1 1 1 1 1 1 1 1 1 1 1 (fun _ => 0) (fun _ _ => 1)
      one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos one_pos
      monotone_const contDiff_const (fun _ => ⟨le_rfl, zero_lt_one⟩)
      (fun _ => continuousOn_const)).1 =
      IsCapillaryBloodOxygenTrajectory 1 1 1 1 1 1 1 1 1 1 1 (fun _ => 0) (fun _ _ => 1) :=
  rfl

end DomainsTest.Biology.Physiology.CapillaryBloodOxygen
