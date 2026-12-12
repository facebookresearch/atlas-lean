/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.HeartPeriodVagalTone

/-!
# Tests of the minimal model of heart period and vagal tone

The respiratory gate is one half at zero, the baroreflex choice selects the linear or the
sigmoidal form, and the model's value records the zero of the sigmoidal baroreflex at normal mean
arterial pressure.
-/

namespace DomainsTest.Biology.Physiology.HeartPeriodVagalTone

open WantedExt.Biology.HeartPeriodVagalToneWanted

example (a : ℝ) : respiratoryGate a 0 = 1 / 2 := by
  simp [respiratoryGate, Real.sigmoid_zero]

example (γ δ V_c R_s T : ℝ) :
    baroreflex true γ δ V_c R_s T = linearBaroreflex γ δ V_c R_s T := rfl

example (γ δ V_c R_s T : ℝ) :
    baroreflex false γ δ V_c R_s T = sigmoidBaroreflex γ δ V_c R_s T := rfl

example (V_c R_s : ℝ) : meanArterialPressure V_c R_s 2 = V_c * R_s / 2 := rfl

example (S₁ S₂ c₀ c₁ c₂ c₃ k₂ a γ V_c R_s T_L0 C_VN0 S_M : ℝ)
    (hV_c : 0 < V_c) (hR_s : 0 < R_s) (linearized : Bool) (A V_A q : ℝ → ℝ) (I : Set ℝ) :
    sigmoidBaroreflex γ 1 V_c R_s (V_c * R_s / 1) = 0 :=
  (minimalModel S₁ S₂ c₀ c₁ c₂ c₃ k₂ a γ 1 V_c R_s T_L0 C_VN0 S_M hV_c hR_s one_pos
    linearized A V_A q I).2.2.2.2.2.1

end DomainsTest.Biology.Physiology.HeartPeriodVagalTone
