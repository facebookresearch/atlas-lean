/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.ObliviousAdversarialLossForm

/-!
# Oblivious adversarial bandits: the regret in loss form, tests

Checks of the loss form on concrete policies and tables. On the two-round table where arm `0` pays
`1` in the first round and arm `1` pays `1` in the second, the loss form of the policy that
switches to arm `1` after observing the reward `1` chooses, on the loss table, the arms that the
policy chooses on the reward table, while the policy itself, reading the losses as rewards, does
not switch; the loss form has loss regret `-1`. On the two-round loss table where arm `0` always
loses `0` and arm `1` always loses `1`, the uniform policy has loss regret `1`: its expected total
loss `1` minus the smallest total loss `0`, that of arm `0`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.Adversarial.LossForm

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- The policy that chooses arm `0` in the first round, and afterwards arm `1` if the first
reward it observed is `1` and arm `0` otherwise. -/
noncomputable def switchPolicy : Policy 2 := fun t h ↦
  PMF.pure (if ht : 0 < t then (if (h ⟨0, ht⟩).2 = 1 then 1 else 0) else 0)

/-- The table on which arm `0` pays `1` in the first round and arm `1` pays `1` in the second;
the other rewards are `0`. -/
def switchTable : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

private theorem advloss_s2_law1 :
    actionLaw (lossPolicy switchPolicy) (fun t i ↦ 1 - switchTable t i) =
      PMF.pure ![0, 1] := by
  have hz : ∀ h, lossPolicy switchPolicy 0 h = PMF.pure 0 := fun _ ↦ rfl
  have e1 : ∀ ht : (0 : ℕ) < 1,
      ((Fin.snoc (default : Fin 0 → Fin 2) 0 : Fin (0 + 1) → Fin 2)) ⟨0, ht⟩ = 0 := fun _ ↦ rfl
  have e2 : ∀ ht : (0 : ℕ) < 1,
      (Fin.init fun t i ↦ 1 - switchTable t i) ⟨0, ht⟩ 0 =
        1 - switchTable 0 0 := fun _ ↦ rfl
  have e3 : switchTable 0 0 = (1 : ℝ) := rfl
  have hcond : ∀ ht : (0 : ℕ) < 1,
      (1 : ℝ) - (history (Fin.init fun t i ↦ 1 - switchTable t i)
        ((Fin.snoc (default : Fin 0 → Fin 2) 0 : Fin (0 + 1) → Fin 2)) ⟨0, ht⟩).2 = 1 := by
    intro ht
    have h2 : (history (Fin.init fun t i ↦ 1 - switchTable t i)
        ((Fin.snoc (default : Fin 0 → Fin 2) 0 : Fin (0 + 1) → Fin 2)) ⟨0, ht⟩).2 = (0 : ℝ) := by
      show (Fin.init fun t i ↦ 1 - switchTable t i) ⟨0, ht⟩
        (((Fin.snoc (default : Fin 0 → Fin 2) 0 : Fin (0 + 1) → Fin 2)) ⟨0, ht⟩) = 0
      rw [e1 ht, e2 ht, e3]
      norm_num
    rw [h2]
    norm_num
  have ho : lossPolicy switchPolicy 1
      (history (Fin.init fun t i ↦ 1 - switchTable t i)
        ((Fin.snoc (default : Fin 0 → Fin 2) 0 : Fin (0 + 1) → Fin 2))) = PMF.pure 1 := by
    simp only [lossPolicy, switchPolicy, dite_eq_left zero_lt_one,
      ite_eq_left (hcond zero_lt_one)]
  simp only [actionLaw_succ, actionLaw_zero, PMF.pure_bind, hz, PMF.pure_map]
  change (lossPolicy switchPolicy 1 (history
      (Fin.init fun t i ↦ 1 - switchTable t i)
      ((Fin.snoc (default : Fin 0 → Fin 2) 0 :
        Fin (0 + 1) → Fin 2)))).map
      (fun i ↦ (Fin.snoc ((Fin.snoc (default : Fin 0 → Fin 2) 0 :
        Fin (0 + 1) → Fin 2)) i : Fin 2 → Fin 2)) = PMF.pure ![0, 1]
  rw [ho, PMF.pure_map]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- On the loss table `1 - switchTable`, the loss form of `switchPolicy` observes the loss `0` of
arm `0` in the first round, reads it as the reward `1`, and switches to arm `1`. -/
example :
    actionLaw (lossPolicy switchPolicy) (fun t i ↦ 1 - switchTable t i) = PMF.pure ![0, 1] := by
  exact advloss_s2_law1

/-- On the same loss table, `switchPolicy` itself reads the loss `0` as the reward `0` and stays
on arm `0`. -/
example : actionLaw switchPolicy (fun t i ↦ 1 - switchTable t i) = PMF.pure ![0, 0] := by
  have hz : ∀ h, switchPolicy 0 h = PMF.pure 0 := fun _ ↦ rfl
  have e1 : ∀ ht : (0 : ℕ) < 1,
      ((Fin.snoc (default : Fin 0 → Fin 2) 0 : Fin (0 + 1) → Fin 2)) ⟨0, ht⟩ = 0 := fun _ ↦ rfl
  have e2 : ∀ ht : (0 : ℕ) < 1,
      (Fin.init fun t i ↦ 1 - switchTable t i) ⟨0, ht⟩ 0 =
        1 - switchTable 0 0 := fun _ ↦ rfl
  have e3 : switchTable 0 0 = (1 : ℝ) := rfl
  have hne : ∀ ht : (0 : ℕ) < 1,
      ¬ (history (Fin.init fun t i ↦ 1 - switchTable t i)
        ((Fin.snoc (default : Fin 0 → Fin 2) 0 : Fin (0 + 1) → Fin 2)) ⟨0, ht⟩).2 = 1 := by
    intro ht
    have h2 : (history (Fin.init fun t i ↦ 1 - switchTable t i)
        ((Fin.snoc (default : Fin 0 → Fin 2) 0 : Fin (0 + 1) → Fin 2)) ⟨0, ht⟩).2 = (0 : ℝ) := by
      show (Fin.init fun t i ↦ 1 - switchTable t i) ⟨0, ht⟩
        (((Fin.snoc (default : Fin 0 → Fin 2) 0 : Fin (0 + 1) → Fin 2)) ⟨0, ht⟩) = 0
      rw [e1 ht, e2 ht, e3]
      norm_num
    rw [h2]
    norm_num
  have ho : switchPolicy 1
      (history (Fin.init fun t i ↦ 1 - switchTable t i)
        ((Fin.snoc (default : Fin 0 → Fin 2) 0 : Fin (0 + 1) → Fin 2))) = PMF.pure 0 := by
    simp only [switchPolicy, dite_eq_left zero_lt_one, ite_eq_right (hne zero_lt_one)]
  simp only [actionLaw_succ, actionLaw_zero, PMF.pure_bind, hz, PMF.pure_map]
  change (switchPolicy 1 (history
      (Fin.init fun t i ↦ 1 - switchTable t i)
      ((Fin.snoc (default : Fin 0 → Fin 2) 0 :
        Fin (0 + 1) → Fin 2)))).map
      (fun i ↦ (Fin.snoc ((Fin.snoc (default : Fin 0 → Fin 2) 0 :
        Fin (0 + 1) → Fin 2)) i : Fin 2 → Fin 2)) = PMF.pure ![0, 0]
  rw [ho, PMF.pure_map]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The loss form of `switchPolicy` has loss regret `-1` on the loss table `1 - switchTable`: the
arms it chooses lose `0` in total, and each fixed arm loses `1`. -/
example : lossRegret (lossPolicy switchPolicy) (fun t i ↦ 1 - switchTable t i) = -1 := by
  have hexp : (PMF.pure ![0, 1]).expect
      (fun a ↦ ∑ t : Fin 2, ((1 : ℝ) - switchTable t (a t))) = 0 := by
    rw [PMF.expect_eq_sum]
    have hsum : ∀ a : Fin 2 → Fin 2,
        (PMF.pure ![0, 1] a).toReal *
          (∑ t : Fin 2, ((1 : ℝ) - switchTable t (a t))) =
          (if a = ![0, 1] then
            (∑ t : Fin 2, ((1 : ℝ) - switchTable t (a t))) else 0) := by
      intro a
      by_cases ha : a = ![0, 1]
      · simp [ha, PMF.pure_apply]
      · simp [ha, PMF.pure_apply]
    rw [Finset.sum_congr (rfl : Finset.univ = Finset.univ)
      (fun a (_ : a ∈ Finset.univ) ↦ hsum a)]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [Fin.sum_univ_two]
    have m0 : (![0, 1] : Fin 2 → Fin 2) 0 = 0 := rfl
    have m1 : (![0, 1] : Fin 2 → Fin 2) 1 = 1 := rfl
    have s00 : switchTable 0 0 = (1 : ℝ) := rfl
    have s11 : switchTable 1 1 = (1 : ℝ) := rfl
    rw [m0, m1, s00, s11]
    norm_num
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ ∑ t : Fin 2, ((1 : ℝ) - switchTable t i)) = 1 := by
    have h0 : (∑ t : Fin 2, ((1 : ℝ) - switchTable t 0)) = 1 := by
      rw [Fin.sum_univ_two]
      have s00 : switchTable 0 0 = (1 : ℝ) := rfl
      have s10 : switchTable 1 0 = (0 : ℝ) := rfl
      rw [s00, s10]
      norm_num
    have h1 : (∑ t : Fin 2, ((1 : ℝ) - switchTable t 1)) = 1 := by
      rw [Fin.sum_univ_two]
      have s01 : switchTable 0 1 = (0 : ℝ) := rfl
      have s11 : switchTable 1 1 = (1 : ℝ) := rfl
      rw [s01, s11]
      norm_num
    apply le_antisymm
    · rw [Finset.inf'_le_iff]
      exact ⟨0, Finset.mem_univ 0, le_of_eq h0⟩
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i
      · exact le_of_eq h0.symm
      · exact le_of_eq h1.symm
  unfold lossRegret
  rw [advloss_s2_law1]
  show (PMF.pure ![0, 1]).expect
      (fun a ↦ ∑ t : Fin 2, ((1 : ℝ) - switchTable t (a t))) -
      Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ ∑ t : Fin 2, ((1 : ℝ) - switchTable t i)) = -1
  rw [hexp, hinf]
  norm_num

/-- The policy that chooses each of two arms with probability `1/2` in every round, whatever the
history. -/
noncomputable def uniformPolicy : Policy 2 := fun _ _ ↦ PMF.uniformFintype (Fin 2)

/-- On the two-round loss table where arm `0` always loses `0` and arm `1` always loses `1`, the
uniform policy has loss regret `1`: its expected total loss `1` minus the smallest total loss `0`,
that of arm `0`. -/
example : lossRegret uniformPolicy (fun (_ : Fin 2) (i : Fin 2) ↦ if i = 0 then 0 else 1) = 1 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have t0 : (if (0 : Fin 2) = 0 then (0 : ℝ) else 1) = 0 := by simp
  have t1 : (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) = 1 := by simp [hne]
  have h0 : (∑ t : Fin 2, ((fun (_ : Fin 2) (i : Fin 2) ↦
      if i = 0 then (0 : ℝ) else 1) t 0)) = 0 := by
    rw [Fin.sum_univ_two]
    simp
  have h1 : (∑ t : Fin 2, ((fun (_ : Fin 2) (i : Fin 2) ↦
      if i = 0 then (0 : ℝ) else 1) t 1)) = 2 := by
    rw [Fin.sum_univ_two]
    show (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) +
      (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) = 2
    rw [t1]
    norm_num
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ ∑ t : Fin 2, ((fun (_ : Fin 2) (i : Fin 2) ↦
        if i = 0 then (0 : ℝ) else 1) t i)) = 0 := by
    apply le_antisymm
    · rw [Finset.inf'_le_iff]
      exact ⟨0, Finset.mem_univ 0, le_of_eq h0⟩
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i
      · exact le_of_eq h0.symm
      · exact le_trans (by norm_num) (le_of_eq h1.symm)
  have hmass : ∀ a : Fin 2 → Fin 2,
      ((actionLaw uniformPolicy (fun (_ : Fin 2) (i : Fin 2) ↦
        if i = 0 then (0 : ℝ) else 1)) a).toReal = (4 : ℝ)⁻¹ := by
    intro a
    rw [actionLaw_apply]
    simp only [uniformPolicy, PMF.uniformFintype_apply, Fintype.card_fin,
      Fin.prod_univ_two, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    norm_num
  have hfsum : (∑ a : Fin 2 → Fin 2, (∑ t : Fin 2,
      ((fun (_ : Fin 2) (i : Fin 2) ↦ if i = 0 then (0 : ℝ) else 1) t (a t)))) = 4 := by
    have c00 : ((![0, 0] : Fin 2 → Fin 2) 0) = 0 := rfl
    have c01 : ((![0, 0] : Fin 2 → Fin 2) 1) = 0 := rfl
    have c10 : ((![0, 1] : Fin 2 → Fin 2) 0) = 0 := rfl
    have c11 : ((![0, 1] : Fin 2 → Fin 2) 1) = 1 := rfl
    have c20 : ((![1, 0] : Fin 2 → Fin 2) 0) = 1 := rfl
    have c21 : ((![1, 0] : Fin 2 → Fin 2) 1) = 0 := rfl
    have c30 : ((![1, 1] : Fin 2 → Fin 2) 0) = 1 := rfl
    have c31 : ((![1, 1] : Fin 2 → Fin 2) 1) = 1 := rfl
    have hcomp := (finTwoArrowEquiv (Fin 2)).symm.sum_comp
      (fun a : Fin 2 → Fin 2 ↦ ∑ t : Fin 2, ((fun (_ : Fin 2) (i : Fin 2) ↦
        if i = 0 then (0 : ℝ) else 1) t (a t)))
    show (∑ a : Fin 2 → Fin 2, (fun b : Fin 2 → Fin 2 ↦ ∑ t : Fin 2,
      ((fun (_ : Fin 2) (i : Fin 2) ↦ if i = 0 then (0 : ℝ) else 1) t (b t))) a) = 4
    rw [← hcomp, Fintype.sum_prod_type]
    simp only [finTwoArrowEquiv_symm_apply, Fin.sum_univ_two]
    rw [c00, c01, c10, c11, c20, c21, c30, c31, t0, t1]
    norm_num
  have hexp : (actionLaw uniformPolicy (fun (_ : Fin 2) (i : Fin 2) ↦
      if i = 0 then (0 : ℝ) else 1)).expect
      (fun a ↦ ∑ t : Fin 2, ((fun (_ : Fin 2) (i : Fin 2) ↦
        if i = 0 then (0 : ℝ) else 1) t (a t))) = 1 := by
    rw [PMF.expect_eq_sum]
    simp only [hmass]
    rw [← Finset.mul_sum]
    simp only [hfsum]
    norm_num
  unfold lossRegret
  simp only [hexp, hinf]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.Adversarial.LossForm
