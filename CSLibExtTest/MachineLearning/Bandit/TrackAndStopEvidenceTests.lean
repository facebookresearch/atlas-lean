/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TrackAndStopEvidence
import MathlibExt.Probability.Statistics.Sequential.KrichevskyTrofimov
import Mathlib.Tactic

/-!
# Tests for the mixture likelihood-ratio evidence on a Bernoulli bandit

A three-round history of a two-armed bandit (arm `0` with reward `1`, arm `1` with reward `0`,
arm `0` with reward `0`) exercises the counts and the evidence with the Krichevsky–Trofimov mass
and the means `1/3` and `2/3`. The two-armed Bernoulli bandit with these means, run with the
adaptive policy that pulls the arm with fewer failures so far, exercises the one-step identity
under the canonical law, the martingale property and Ville's bound.
-/

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStopEvidence

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
  MathlibExt.Probability.Statistics

/-! ### Counts on a three-round history -/

/-- Arm `0` with reward `1`, arm `1` with reward `0`, arm `0` with reward `0`. -/
noncomputable def h3 : History 2 3 := ![((0 : Fin 2), (1 : ℝ)), (1, 0), (0, 0)]

/-- `successCount_eq_sum`: arm `0` has one success. -/
theorem successCount_zero_h3 : successCount (0 : Fin 2) h3 = 1 := by
  rw [successCount_eq_sum]
  simp [h3, Fin.sum_univ_three]

/-- `successCount_eq_sum`: arm `1` has no success. -/
theorem successCount_one_h3 : successCount (1 : Fin 2) h3 = 0 := by
  rw [successCount_eq_sum]
  simp [h3, Fin.sum_univ_three]

theorem pullCount_zero_h3 : pullCount (0 : Fin 2) h3 = 2 := by
  rw [pullCount_eq_sum]
  simp [h3, Fin.sum_univ_three]

theorem pullCount_one_h3 : pullCount (1 : Fin 2) h3 = 1 := by
  rw [pullCount_eq_sum]
  simp [h3, Fin.sum_univ_three]

/-- `successCount_add_failCount`: arm `0` has `2 - 1 = 1` failure. -/
theorem failCount_zero_h3 : failCount (0 : Fin 2) h3 = 1 := by
  have h := successCount_add_failCount (0 : Fin 2) h3
  rw [successCount_zero_h3, pullCount_zero_h3] at h
  omega

/-- `successCount_add_failCount`: arm `1` has `1 - 0 = 1` failure. -/
theorem failCount_one_h3 : failCount (1 : Fin 2) h3 = 1 := by
  have h := successCount_add_failCount (1 : Fin 2) h3
  rw [successCount_one_h3, pullCount_one_h3] at h
  omega

-- `failCount_le_pullCount`, an equality here: one failure in one pull.
example : failCount (1 : Fin 2) h3 ≤ pullCount 1 h3 := failCount_le_pullCount 1 h3

-- `successCount_snoc`: a fourth round pulling arm `1` with reward `1` gives it one success.
example :
    successCount (1 : Fin 2) (Fin.snoc h3 ((1 : Fin 2), (1 : ℝ)) : History 2 (3 + 1)) = 1 := by
  rw [successCount_snoc, successCount_one_h3]
  simp

-- `failCount_snoc`: a reward `1/2`, which no Bernoulli arm gives, counts as a failure.
example :
    failCount (0 : Fin 2) (Fin.snoc h3 ((0 : Fin 2), (1 / 2 : ℝ)) : History 2 (3 + 1)) = 2 := by
  rw [failCount_snoc, failCount_zero_h3]
  norm_num

/-! ### The two-armed Bernoulli instance and the evidence -/

/-- The means `1/3` and `2/3`. -/
noncomputable def means (i : Fin 2) : unitInterval :=
  if i = 0 then ⟨1 / 3, by constructor <;> norm_num⟩ else ⟨2 / 3, by constructor <;> norm_num⟩

theorem means_zero : (means 0 : ℝ) = 1 / 3 := by simp [means]

theorem means_one : (means 1 : ℝ) = 2 / 3 := by simp [means]

theorem means_mem (i : Fin 2) : (means i : ℝ) ∈ Set.Ioo 0 1 := by
  fin_cases i <;> norm_num [means, Set.mem_Ioo]

/-- The two-armed bandit whose arm `i` gives reward `1` with probability `means i` and reward `0`
otherwise. -/
noncomputable def experiment : StochasticBandit 2 where
  law i := bernoulliMeasure (1 : ℝ) 0 (means i)
  isProbabilityMeasure_law _ := inferInstance

/-- An adaptive policy: pull arm `0` if it has had at most as many failures as arm `1`, else arm
`1`. Its measurability uses `measurable_failCount`. -/
noncomputable def fewerFailures : Policy 2 where
  kernel t := Kernel.deterministic
    (fun h : History 2 t => if failCount (0 : Fin 2) h ≤ failCount (1 : Fin 2) h then 0 else 1)
    ((measurable_of_countable fun c : ℕ × ℕ => if c.1 ≤ c.2 then (0 : Fin 2) else 1).comp
      ((measurable_failCount 0).prodMk (measurable_failCount 1)))
  isMarkovKernel_kernel _ := inferInstance

/-- The Krichevsky–Trofimov mass is a sequential count mass. -/
theorem ktCountMass : IsSequentialCountMass ktMass :=
  ⟨ktMass_zero_zero, ktMass_pos, ktMass_succ_add⟩

/-- `countMassEvidence` on `h3`: arm `0` contributes `kt(1, 1) / ((1/3)(2/3)) = 9/16` and arm `1`
contributes `kt(0, 1) / (1/3) = 3/2`. -/
theorem countMassEvidence_h3 : countMassEvidence ktMass means {0, 1} h3 = 27 / 32 := by
  simp only [countMassEvidence, countMassRatio]
  rw [Finset.prod_pair (by decide), successCount_zero_h3, failCount_zero_h3, successCount_one_h3,
    failCount_one_h3, means_zero, means_one]
  norm_num [ktMass, Nat.factorial, Finset.prod_range_succ]

-- `countMassEvidence_nonneg`.
example : 0 ≤ countMassEvidence ktMass means {0, 1} h3 :=
  countMassEvidence_nonneg ktCountMass means _ h3

-- `countMassEvidence_zero`: the empty history has evidence `1`.
example : countMassEvidence ktMass means {0, 1} (default : History 2 0) = 1 :=
  countMassEvidence_zero ktCountMass means _ _

-- `countMassEvidence_le` on `h3`, a three-round history.
example : countMassEvidence ktMass means {0, 1} h3 ≤
    ∏ i ∈ ({0, 1} : Finset (Fin 2)), ((means i : ℝ)⁻¹ ^ 3 * (1 - (means i : ℝ))⁻¹ ^ 3) :=
  countMassEvidence_le ktCountMass means_mem _ h3

-- `countMassEvidence_snoc_of_notMem`: with `A = {0}`, a fourth round pulling arm `1` leaves the
-- evidence at arm `0`'s factor `9/16`.
example : countMassEvidence ktMass means {0}
    (Fin.snoc h3 ((1 : Fin 2), (1 : ℝ)) : History 2 (3 + 1)) = 9 / 16 := by
  rw [countMassEvidence_snoc_of_notMem means h3 (by decide) 1]
  simp only [countMassEvidence, countMassRatio, Finset.prod_singleton]
  rw [successCount_zero_h3, failCount_zero_h3, means_zero]
  norm_num [ktMass, Nat.factorial]

-- `countMassEvidence_snoc_step` at `h3` and arm `1`: averaging over the next reward of arm `1`
-- gives back `27/32`.
example : (2 / 3 : ℝ) * countMassEvidence ktMass means {0, 1}
      (Fin.snoc h3 ((1 : Fin 2), (1 : ℝ)) : History 2 (3 + 1)) +
    (1 - 2 / 3) * countMassEvidence ktMass means {0, 1}
      (Fin.snoc h3 ((1 : Fin 2), (0 : ℝ)) : History 2 (3 + 1)) = 27 / 32 := by
  rw [← means_one, countMassEvidence_snoc_step ktCountMass means_mem _ h3 1, countMassEvidence_h3]

-- `setIntegral_preimage_init_countMassEvidence` and `measurable_countMassEvidence`: under the
-- adaptive policy, the evidence after one round has expectation `1`.
example : ∫ h, countMassEvidence ktMass means {0, 1} h ∂canonicalLaw experiment fewerFailures 1 =
    1 := by
  have h := setIntegral_preimage_init_countMassEvidence experiment fewerFailures (fun _ => rfl)
    means_mem ktCountMass {0, 1} (n := 0) MeasurableSet.univ
  rw [Set.preimage_univ, Measure.restrict_univ, Measure.restrict_univ, canonicalLaw_zero,
    integral_dirac' _ _ (measurable_countMassEvidence _ _ _).stronglyMeasurable,
    countMassEvidence_zero ktCountMass] at h
  exact h

-- `evidenceProcess_zero` on the trajectory that always pulls arm `0` with reward `1`.
example : evidenceProcess ktMass means {0, 1} 0 (fun _ => ((0 : Fin 2), (1 : ℝ))) = 1 :=
  evidenceProcess_zero ktCountMass means _ _

-- `martingale_evidenceProcess`: under the adaptive policy the evidence has expectation `1` at
-- every time.
example (n : ℕ) :
    ∫ ω, evidenceProcess ktMass means {0, 1} n ω ∂trajectoryLaw experiment fewerFailures = 1 := by
  have hm := martingale_evidenceProcess experiment fewerFailures (fun _ => rfl) means_mem
    ktCountMass {0, 1}
  have h := hm.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  rw [← h]
  simp [evidenceProcess_zero ktCountMass]

-- `trajectoryLaw_real_exists_le_evidenceProcess` with `δ = 1/20`: under the adaptive policy the
-- evidence ever reaches `20` with probability at most `1/20`.
example : (trajectoryLaw experiment fewerFailures).real
    {ω | ∃ n, 20 ≤ evidenceProcess ktMass means {0, 1} n ω} ≤ 1 / 20 := by
  have h := trajectoryLaw_real_exists_le_evidenceProcess experiment fewerFailures (fun _ => rfl)
    means_mem ktCountMass {0, 1} (δ := 1 / 20) (by norm_num)
  norm_num at h ⊢
  exact h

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

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopEvidence
