/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TrackAndStopEvidence
import Mathlib.Tactic.Positivity

/-! # Tests for the mixture likelihood-ratio evidence on a Bernoulli bandit -/

open Cslib.MachineLearning.Bandit MathlibExt.Probability.Statistics

-- The constant predictive kernel `q(s, f) = (1/2)^(s + f)` is a sequential count mass.
example : IsSequentialCountMass (fun s f => (1 / 2 : ℝ) ^ (s + f)) where
  zero_zero := by simp
  pos s f := by positivity
  succ_add s f := by
    rw [show s + 1 + f = s + f + 1 by omega, show s + (f + 1) = s + f + 1 by omega, pow_succ]
    ring

-- A one-round history in which arm `0` gave reward `1`: one success, no failure.
example : successCount (0 : Fin 2) (fun _ : Fin 1 => ((0 : Fin 2), (1 : ℝ))) = 1 := by
  simp [successCount]

example : failCount (0 : Fin 2) (fun _ : Fin 1 => ((0 : Fin 2), (0 : ℝ))) = 1 := by
  simp [failCount, successCount, pullCount]

/--
info: 'Cslib.MachineLearning.Bandit.successCount_le_pullCount' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms successCount_le_pullCount

/--
info: 'MathlibExt.Probability.Statistics.countMassRatio_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms countMassRatio_step

/--
info: 'Cslib.MachineLearning.Bandit.countMassEvidence_snoc_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms countMassEvidence_snoc_step

/--
info: 'Cslib.MachineLearning.Bandit.setIntegral_preimage_init_countMassEvidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_preimage_init_countMassEvidence

/--
info: 'Cslib.MachineLearning.Bandit.martingale_evidenceProcess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms martingale_evidenceProcess

/--
info: 'Cslib.MachineLearning.Bandit.trajectoryLaw_real_exists_le_evidenceProcess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trajectoryLaw_real_exists_le_evidenceProcess
