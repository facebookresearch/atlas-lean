/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.TelegraphSegmentedElongation
import Mathlib.Tactic.NormNum

/-! # Checks on a two-segment gene with premature detachment -/

open TelegraphElongation

private def rates : Rates where
  su := 1
  sb := 1
  r := 4
  k := 2
  d := 2
  dm := 1
  su_pos := by norm_num
  sb_nonneg := by norm_num
  r_nonneg := by norm_num
  k_pos := by norm_num
  d_nonneg := by norm_num
  dm_pos := by norm_num

example : rates.profile 2 1 = 1 / 2 ∧ rates.profile 2 2 = 1 / 4 ∧
    rates.profile 2 3 = 1 / 2 := by norm_num [Rates.profile, rates]

example : rates.covProfile 2 0 0 = 1 / 4 ∧ rates.covProfile 2 0 1 = 1 / 6 ∧
    rates.covProfile 2 0 3 = 1 / 27 := by
  obtain ⟨h, hm⟩ := rates.promoter_weights 2
  simp only [Rates.covProfile, Rates.extra, h 0 (by decide), h 1 (by decide), hm]
  norm_num [Rates.shot, Rates.profile, rates]

example : rates.jumpNoise 2 0 1 = 0 ∧ rates.jumpNoise 2 1 2 = -1 ∧
    rates.jumpNoise 2 2 3 = -(1 / 2) := by
  norm_num [Rates.jumpNoise, Rates.noiseAt, Rates.shot, Rates.profile, Rates.gain, Rates.loss,
    rates]

private def noInput : Rates :=
  { rates with sb := 0, r := 0, d := 0, sb_nonneg := le_rfl, r_nonneg := le_rfl,
               d_nonneg := le_rfl }

open MeasureTheory ProbabilityTheory

-- With no initiation or detachment, forward transfer and mature clearance still drain the chain.
example (Q : Measure (Fin 2 → ℕ)) [IsProbabilityMeasure Q]
    (hQ : OpenTransportBalance (fun _ => 0) (fun i => if i.val < 1 then 0 else 1)
      (fun i j => if i.val + 1 = j.val then 2 else 0) Q) :
    Q.real {0} = 1 := by
  have h := noInput.constitutive_stationary_law_unique (L := 1) (by decide) rfl Q (by
    simpa [noInput, rates] using hQ)
  rw [h]
  calc _ = ∏ i : Fin 2, (poissonMeasure ((noInput.profile 1 (i.val + 1)).toNNReal)).real {0} := by
          simp [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
       _ = 1 := by simp [poissonMeasure_real_singleton, Rates.profile, noInput, rates]
