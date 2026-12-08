/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.DDCFixationChain

/-!
# Tests for the DDC fixation chain

Concrete checks on two subfunctions: the initial state is unresolved with
positive total rate, both resolution modes are absorbing for the constructed
chain, and each permitted-mutation class preserves nonempty carrier sets with
the expected destinations. With distinct loss and null rates the total rate is
eight, and the loss and null destinations have the normalized transition
probabilities one eighth and one quarter.
-/

namespace DomainsTest.Biology.DDCFixationChain

open WantedExt.Biology.DDCFixationChainWanted

private def sNonfunc : State 2 :=
  fun _ => ⟨({0} : Finset Copy), ⟨0, Finset.mem_singleton_self 0⟩⟩

private def sSubfunc : State 2 :=
  fun j => if j = 0 then ⟨({0} : Finset Copy), ⟨0, Finset.mem_singleton_self 0⟩⟩
    else ⟨({1} : Finset Copy), ⟨1, Finset.mem_singleton_self 1⟩⟩

private def sPartial : State 2 :=
  fun j => if j = 0 then ⟨({0} : Finset Copy), ⟨0, Finset.mem_singleton_self 0⟩⟩
    else ⟨Finset.univ, Finset.univ_nonempty⟩

private def sLossTarget : State 2 :=
  fun j => if j = 0 then ⟨({1} : Finset Copy), ⟨1, Finset.mem_singleton_self 1⟩⟩
    else ⟨Finset.univ, Finset.univ_nonempty⟩

private def sNullTarget : State 2 :=
  fun _ => ⟨({1} : Finset Copy), ⟨1, Finset.mem_singleton_self 1⟩⟩

theorem initialState_not_resolved : ¬Resolved (initialState 2) := by
  unfold Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState
  decide

theorem sNonfunc_resolved : Resolved sNonfunc := by
  unfold Resolved Nonfunctionalized Subfunctionalized SoleCarrier sNonfunc
  decide

theorem sSubfunc_resolved : Resolved sSubfunc := by
  unfold Resolved Nonfunctionalized Subfunctionalized SoleCarrier sSubfunc
  decide

theorem sPartial_not_resolved : ¬Resolved sPartial := by
  unfold Resolved Nonfunctionalized Subfunctionalized SoleCarrier sPartial
  decide

theorem totalRate_initial_pos : 0 < totalRate 1 1 (initialState 2) := by
  obtain ⟨M, encode, P, μ, ℱ, hProb, hMarkov, hae, hpos, hnonempty, hprob⟩ :=
    fixationChain_exists 2 (by norm_num) 1 1 (by norm_num) (by norm_num)
  exact hpos _ initialState_not_resolved

private theorem absorbing_of_resolved {M : ℕ} {encode : State 2 ≃ Fin (M + 1)}
    {P : StochasticMatrix M}
    (hprob : ∀ s t : State 2, P.prob (encode s) (encode t) = transitionProbability 1 1 s t)
    (s : State 2) (hs : Resolved s) : P.prob (encode s) (encode s) = 1 := by
  rw [hprob]
  unfold transitionProbability
  rw [ite_eq_left hs, ite_eq_left rfl]

theorem nonfunc_absorbing : ∃ (M : ℕ) (encode : State 2 ≃ Fin (M + 1)) (P : StochasticMatrix M),
    P.prob (encode sNonfunc) (encode sNonfunc) = 1 := by
  obtain ⟨M, encode, P, μ, ℱ, hProb, hMarkov, hae, hpos, hnonempty, hprob⟩ :=
    fixationChain_exists 2 (by norm_num) 1 1 (by norm_num) (by norm_num)
  exact ⟨M, encode, P, absorbing_of_resolved hprob sNonfunc sNonfunc_resolved⟩

theorem subfunc_absorbing : ∃ (M : ℕ) (encode : State 2 ≃ Fin (M + 1)) (P : StochasticMatrix M),
    P.prob (encode sSubfunc) (encode sSubfunc) = 1 := by
  obtain ⟨M, encode, P, μ, ℱ, hProb, hMarkov, hae, hpos, hnonempty, hprob⟩ :=
    fixationChain_exists 2 (by norm_num) 1 1 (by norm_num) (by norm_num)
  exact ⟨M, encode, P, absorbing_of_resolved hprob sSubfunc sSubfunc_resolved⟩

theorem permitted_loss_example : Permitted (initialState 2) (.inl (0, 0)) := by
  unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState
  decide

theorem permitted_null_example : Permitted (initialState 2) (.inr 0) := by
  unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState
  decide

theorem sole_loss_not_permitted : ¬Permitted sPartial (.inl (0, 0)) := by
  unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier sPartial
  decide

theorem nonsole_loss_permitted : Permitted sPartial (.inl (1, 0)) := by
  unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier sPartial
  decide

theorem null_without_sole_permitted : Permitted sPartial (.inr 1) := by
  unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier sPartial
  decide

theorem null_with_sole_not_permitted : ¬Permitted sPartial (.inr 0) := by
  unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier sPartial
  decide

theorem permitted_loss_stays_nonempty :
    ∀ j : Fin 2, (mutationResult (initialState 2) (.inl (0, 0)) j).Nonempty := by
  obtain ⟨M, encode, P, μ, ℱ, hProb, hMarkov, hae, hpos, hnonempty, hprob⟩ :=
    fixationChain_exists 2 (by norm_num) 1 1 (by norm_num) (by norm_num)
  exact hnonempty _ _ permitted_loss_example

theorem loss_result_example :
    mutationResult (initialState 2) (.inl (0, 0)) 0 = ({1} : Finset Copy) := by
  decide

theorem null_result_example :
    mutationResult (initialState 2) (.inr 0) 1 = ({1} : Finset Copy) := by
  decide

theorem permitted_null_stays_nonempty :
    ∀ j : Fin 2, (mutationResult (initialState 2) (.inr 0) j).Nonempty := by
  obtain ⟨M, encode, P, μ, ℱ, hProb, hMarkov, hae, hpos, hnonempty, hprob⟩ :=
    fixationChain_exists 2 (by norm_num) 1 1 (by norm_num) (by norm_num)
  exact hnonempty _ _ permitted_null_example

private theorem all_permitted_initial :
    ∀ e : Mutation 2, Permitted (initialState 2) e := by
  intro e
  cases e with
  | inl ec =>
    obtain ⟨j, c⟩ := ec
    fin_cases j <;> fin_cases c <;>
      (unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState; decide)
  | inr c =>
    fin_cases c <;>
      (unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState; decide)

theorem totalRate_initial_distinct : totalRate 1 2 (initialState 2) = 8 := by
  classical
  unfold totalRate
  have h : ∀ e : Mutation 2, (if Permitted (initialState 2) e then mutationRate 1 2 e else (0:ℝ)) = mutationRate 1 2 e := fun e => ite_eq_left (all_permitted_initial e)
  simp only [h]
  simp only [mutationRate]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

theorem destinationRate_loss_distinct :
    destinationRate 1 2 (initialState 2) sLossTarget = 1 := by
  classical
  unfold destinationRate
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : (Permitted (initialState 2) ((.inl ((0:Fin 2), (0:Copy)) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inl ((0:Fin 2), (0:Copy)) : Mutation 2)) j = (sLossTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sLossTarget mutationResult
    decide
  have h01 : ¬(Permitted (initialState 2) ((.inl ((0:Fin 2), (1:Copy)) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inl ((0:Fin 2), (1:Copy)) : Mutation 2)) j = (sLossTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sLossTarget mutationResult
    decide
  have h10 : ¬(Permitted (initialState 2) ((.inl ((1:Fin 2), (0:Copy)) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inl ((1:Fin 2), (0:Copy)) : Mutation 2)) j = (sLossTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sLossTarget mutationResult
    decide
  have h11 : ¬(Permitted (initialState 2) ((.inl ((1:Fin 2), (1:Copy)) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inl ((1:Fin 2), (1:Copy)) : Mutation 2)) j = (sLossTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sLossTarget mutationResult
    decide
  have hn0 : ¬(Permitted (initialState 2) ((.inr (0:Copy) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inr (0:Copy) : Mutation 2)) j = (sLossTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sLossTarget mutationResult
    decide
  have hn1 : ¬(Permitted (initialState 2) ((.inr (1:Copy) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inr (1:Copy) : Mutation 2)) j = (sLossTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sLossTarget mutationResult
    decide
  rw [ite_eq_left h00, ite_eq_right h01, ite_eq_right h10, ite_eq_right h11, ite_eq_right hn0, ite_eq_right hn1]
  simp only [mutationRate]
  norm_num

theorem destinationRate_null_distinct :
    destinationRate 1 2 (initialState 2) sNullTarget = 2 := by
  classical
  unfold destinationRate
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : ¬(Permitted (initialState 2) ((.inl ((0:Fin 2), (0:Copy)) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inl ((0:Fin 2), (0:Copy)) : Mutation 2)) j = (sNullTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sNullTarget mutationResult
    decide
  have h01 : ¬(Permitted (initialState 2) ((.inl ((0:Fin 2), (1:Copy)) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inl ((0:Fin 2), (1:Copy)) : Mutation 2)) j = (sNullTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sNullTarget mutationResult
    decide
  have h10 : ¬(Permitted (initialState 2) ((.inl ((1:Fin 2), (0:Copy)) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inl ((1:Fin 2), (0:Copy)) : Mutation 2)) j = (sNullTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sNullTarget mutationResult
    decide
  have h11 : ¬(Permitted (initialState 2) ((.inl ((1:Fin 2), (1:Copy)) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inl ((1:Fin 2), (1:Copy)) : Mutation 2)) j = (sNullTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sNullTarget mutationResult
    decide
  have hn0 : (Permitted (initialState 2) ((.inr (0:Copy) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inr (0:Copy) : Mutation 2)) j = (sNullTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sNullTarget mutationResult
    decide
  have hn1 : ¬(Permitted (initialState 2) ((.inr (1:Copy) : Mutation 2)) ∧ (∀ j, mutationResult (initialState 2) ((.inr (1:Copy) : Mutation 2)) j = (sNullTarget j).val)) := by
    unfold Permitted Resolved Nonfunctionalized Subfunctionalized SoleCarrier initialState sNullTarget mutationResult
    decide
  rw [ite_eq_right h00, ite_eq_right h01, ite_eq_right h10, ite_eq_right h11, ite_eq_left hn0, ite_eq_right hn1]
  simp only [mutationRate]
  norm_num

theorem loss_prob_distinct : ∃ (M : ℕ) (encode : State 2 ≃ Fin (M + 1)) (P : StochasticMatrix M),
    P.prob (encode (initialState 2)) (encode sLossTarget) = 1 / 8 := by
  obtain ⟨M, encode, P, μ, ℱ, hProb, hMarkov, hae, hpos, hnonempty, hprob⟩ :=
    fixationChain_exists 2 (by norm_num) 1 2 (by norm_num) (by norm_num)
  refine ⟨M, encode, P, ?_⟩
  rw [hprob]
  unfold transitionProbability
  rw [ite_eq_right initialState_not_resolved]
  rw [destinationRate_loss_distinct, totalRate_initial_distinct]

theorem null_prob_distinct : ∃ (M : ℕ) (encode : State 2 ≃ Fin (M + 1)) (P : StochasticMatrix M),
    P.prob (encode (initialState 2)) (encode sNullTarget) = 1 / 4 := by
  obtain ⟨M, encode, P, μ, ℱ, hProb, hMarkov, hae, hpos, hnonempty, hprob⟩ :=
    fixationChain_exists 2 (by norm_num) 1 2 (by norm_num) (by norm_num)
  refine ⟨M, encode, P, ?_⟩
  rw [hprob]
  unfold transitionProbability
  rw [ite_eq_right initialState_not_resolved]
  rw [destinationRate_null_distinct, totalRate_initial_distinct]
  norm_num

end DomainsTest.Biology.DDCFixationChain
