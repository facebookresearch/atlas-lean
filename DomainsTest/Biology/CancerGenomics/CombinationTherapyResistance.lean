/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CombinationTherapyResistance

/-!
# Tests for the multitype birth–death model of combination-therapy resistance

Concrete checks of the cell types, parameters, mutation and offspring probabilities, phase
rates, event rates and successors, initial states, the law of the driving steps (through the
extinction probabilities of fully resistant lineages), the lesion path and the parameters
`s`, `s'`, with positive and negative examples.
-/

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process
open Domains.Biology.CancerGenomics.CombinationTherapyResistance

namespace DomainsTest.Biology.CancerGenomics.CombinationTherapyResistance

@[expose] public section

noncomputable section

/-- Two drugs, `u = 1/10`, one mutation of each class, `b = 2`, `d = 1`, `b' = 1`, `d' = 3`,
treatment at `M = 5` cells. -/
def p0 : Params 2 where
  u := 1 / 10
  n := fun _ => 1
  b := 2
  d := 1
  b' := 1
  d' := 3
  M := 5

/-- The same parameters with `d = 3 > b`. -/
def pBad : Params 2 := { p0 with d := 3 }

/-! ### Cell types -/

example : (univ : CellType 2) = {0, 1} := by decide

example : ((∅ : CellType 2) ⊆ {0}) ∧ ¬ (({0} : CellType 2) ⊆ {1}) := by decide

/-! ### Admissible parameters -/

private lemma sum_n_p0 : ∑ A ∈ (univ : Finset (Finset (Fin 2))).erase ∅, (p0.n A : ℝ) = 3 := by
  simp [p0, Finset.sum_const]

theorem p0_isValid : p0.IsValid where
  u_pos := by norm_num [p0]
  d_pos := by norm_num [p0]
  d_lt_b := by norm_num [p0]
  treat_pos := by norm_num [p0]
  treat_lt := by norm_num [p0]
  M_pos := by norm_num [p0]
  mut_le_one := by
    rw [sum_n_p0]
    norm_num [p0]

example : ¬ pBad.IsValid := fun h => by
  have := h.d_lt_b
  norm_num [pBad, p0] at this

/-! ### Mutation and offspring probabilities -/

example : mutProb p0 ∅ = 7 / 10 := by
  rw [mutProb, ite_eq_left rfl, sum_n_p0]
  norm_num [p0]

example : mutProb p0 {0} = 1 / 10 := by
  rw [mutProb, ite_eq_right (by decide)]
  norm_num [p0]

example : mutProb p0 ∅ ≠ 1 := by
  rw [mutProb, ite_eq_left rfl, sum_n_p0]
  norm_num [p0]

example : offspringProb p0 ∅ {0} = 1 / 10 := by
  rw [(offspringProb_two_drugs p0).1]
  norm_num [p0]

example : offspringProb p0 ∅ ∅ = 7 / 10 := by
  rw [(offspringProb_two_drugs p0).2.2.2.1]
  norm_num [p0]

example : offspringProb p0 {0} univ = 1 / 5 := by
  rw [(offspringProb_two_drugs p0).2.2.2.2.1]
  norm_num [p0]

example : offspringProb p0 {1} {1} = 4 / 5 := by
  rw [(offspringProb_two_drugs p0).2.2.2.2.2.2.2.1]
  norm_num [p0]

-- A resistant cell never has a less resistant offspring.
example : offspringProb p0 {0} ∅ = 0 :=
  offspringProb_eq_zero_of_not_subset p0 (by decide)

example : offspringProb p0 {0} {1} = 0 :=
  offspringProb_eq_zero_of_not_subset p0 (by decide)

example : offspringProb p0 univ univ = 1 := offspringProb_univ p0

example : ∑ τ, offspringProb p0 {0} τ = 1 := sum_offspringProb p0 {0}

/-! ### Phase rates -/

example : birthRate p0 false {0} = 2 := by simp [birthRate, p0]

example : birthRate p0 true {0} = 1 := by simp [birthRate, p0]

example : birthRate p0 true univ = 2 := by simp [birthRate, p0]

example : deathRate p0 true ∅ = 3 := by
  simp [deathRate, p0, (by decide : ¬ (∅ : CellType 2) = univ)]

example : deathRate p0 false ∅ = 1 := by simp [deathRate, p0]

example : deathRate p0 true univ ≠ 3 := by norm_num [deathRate, p0]

/-! ### States, events and successors -/

private lemma total_single (f : Bool) : total ((Pi.single ∅ 1, f) : State 2) = 1 := by
  simp [total, Finset.sum_pi_single']

example : total (initial 5 : State 2) = 1 := total_single _

example : (initial 1 : State 2).2 = true := by simp [initial, mark, total_single]

example : (initial 5 : State 2).2 = false := by simp [initial, mark, total_single]

example : (mark 2 ((Pi.single ∅ 1, false) : State 2)).2 = false := by
  simp [mark, total_single]

example : total (resistantStart 3 : State 2) = 3 := by
  simp [total, resistantStart, Finset.sum_pi_single']

example : (resistantStart 3 : State 2).1 ∅ = 0 := by
  simp [resistantStart, (by decide : ¬ (∅ : CellType 2) = univ)]

example : rate p0 (∅, none) (initial 5) = 1 := by
  rw [rate_death p0_isValid]
  simp [deathRate, p0, initial, mark, total_single, (by decide : ¬ (∅ : CellType 2) = univ)]

example : rate p0 ({0}, none) (initial 5) = 0 := by
  rw [rate_death p0_isValid]
  simp [initial, mark]

example : rate p0 (∅, some {0}) (initial 5) = 1 / 5 := by
  rw [rate_division p0_isValid, mutProb, ite_eq_right (by decide)]
  simp [birthRate, p0, initial, mark, total_single, (by decide : ¬ (∅ : CellType 2) = univ)]
  norm_num

private lemma update_single_zero :
    Function.update (Pi.single ∅ 1 : CellType 2 → ℕ) ∅ 0 = 0 := by
  funext σ
  by_cases h : σ = ∅
  · subst h
    simp
  · simp [h]

example : total (afterEvent p0 (∅, none) (initial 5)) = 0 := by
  simp [afterEvent, initial, mark, update_single_zero, total]

example : (afterEvent p0 (∅, some {0}) (initial 5)).1 {0} = 1 := by
  simp [afterEvent, initial, mark, total_single]

example : (afterEvent p0 (∅, some {0}) (initial 5)).1 ∅ = 1 := by
  simp [afterEvent, initial, mark, total_single]

/-! ### `s` and `s'` -/

example : survivalProb 2 1 = 1 / 2 := by norm_num [survivalProb]

example : survivalProb 1 3 = -2 := by norm_num [survivalProb]

example : survivalProb p0.b p0.d ∈ Set.Ioo 0 1 :=
  survivalProb_mem_Ioo (by norm_num [p0]) (by norm_num [p0])

example : survivalProb p0.b' p0.d' < 0 := survivalProb_neg (by norm_num [p0]) (by norm_num [p0])

/-! ### The law of the driving steps: extinction of fully resistant lineages -/

example : inputLaw p0 {ω | ∃ n, total (ctmcJumpChain (resistantStart 1) ω n) = 0} =
    ENNReal.ofReal (1 / 2) := by
  rw [extinctionProb_resistant p0_isValid 1]
  norm_num [p0]

example : inputLaw p0 {ω | ∃ n, total (ctmcJumpChain (resistantStart 2) ω n) = 0} =
    ENNReal.ofReal (1 / 4) := by
  rw [extinctionProb_resistant p0_isValid 2]
  norm_num [p0]

-- The law discriminates: the extinction probability of one resistant cell is not `1`.
example : inputLaw p0 {ω | ∃ n, total (ctmcJumpChain (resistantStart 1) ω n) = 0} ≠ 1 := by
  rw [extinctionProb_resistant p0_isValid 1]
  norm_num [p0]

example : inputLaw p0 {ω | ∀ n, total (ctmcJumpChain (resistantStart 1) ω n) ≠ 0} =
    ENNReal.ofReal (1 / 2) := by
  rw [survivalProb_resistant p0_isValid]
  norm_num [survivalProb, p0]

-- An empty lesion is extinct from the start.
example : inputLaw p0 {ω | ∃ n, total (ctmcJumpChain (resistantStart 0) ω n) = 0} = 1 := by
  rw [extinctionProb_resistant p0_isValid 0]
  simp

/-! ### Eradication and fully resistant cells -/

example : ∀ᵐ ω ∂inputLaw p0,
    (∃ n, total (ctmcJumpChain (initial p0.M) ω n) = 0) ↔
      ∃ n, ∀ m ≥ n, (ctmcJumpChain (initial p0.M) ω m).1 univ = 0 :=
  WantedExt.Biology.CancerGenomics.CombinationTherapyResistanceWanted.ae_eradicated_iff p0
    p0_isValid

-- A lesion that is never eradicated almost surely holds fully resistant cells at arbitrarily
-- late steps.
example : ∀ᵐ ω ∂inputLaw p0, (∀ n, total (ctmcJumpChain (initial p0.M) ω n) ≠ 0) →
    ∀ n, ∃ m ≥ n, (ctmcJumpChain (initial p0.M) ω m).1 univ ≠ 0 := by
  have h0 := WantedExt.Biology.CancerGenomics.CombinationTherapyResistanceWanted.ae_eradicated_iff
    p0 p0_isValid
  filter_upwards [h0] with ω h hne n
  by_contra hc
  push Not at hc
  obtain ⟨j, hj⟩ := h.2 ⟨n, hc⟩
  exact hne j hj

/-! ### The lesion path for an explicit step sequence -/

/-- Every step kills a type-`∅` cell, with clock `1`. -/
def deathSteps : ℕ → (State 2 → State 2) × ℝ := fun _ => (afterEvent p0 (∅, none), 1)

private lemma holdRate_pos' (z : State 2) : 0 < EventJumpHold.holdRate (rate p0) z :=
  EventJumpHold.holdRate_pos _ (rate_nonneg p0) z

private lemma jumpTime_lt (n : ℕ) :
    JumpHold.jumpTime (EventJumpHold.holdRate (rate p0)) (initial 5) deathSteps n <
      JumpHold.jumpTime (EventJumpHold.holdRate (rate p0)) (initial 5) deathSteps (n + 1) := by
  simp only [JumpHold.jumpTime, Finset.sum_range_succ, JumpHold.holdingTime, deathSteps]
  exact lt_add_of_pos_right _ (div_pos one_pos (holdRate_pos' _))

example : lesion p0 deathSteps 0 = initial 5 := by
  have h := JumpHold.path_eq_ctmcJumpChain (k := 0) (s := 0) holdRate_pos'
    (x := initial 5) (ω := deathSteps) (fun _ => zero_le_one) (by simp [JumpHold.jumpTime])
    (by simpa [JumpHold.jumpTime] using jumpTime_lt 0)
  exact h

example : total (lesion p0 deathSteps
    (JumpHold.jumpTime (EventJumpHold.holdRate (rate p0)) (initial 5) deathSteps 1)) = 0 := by
  have h := JumpHold.path_eq_ctmcJumpChain (k := 1) holdRate_pos'
    (x := initial 5) (ω := deathSteps) (fun _ => zero_le_one) le_rfl (jumpTime_lt 1)
  change total (JumpHold.path _ (initial 5 : State 2) _ _) = 0
  rw [h]
  simp [ctmcJumpChain, deathSteps, afterEvent, initial, mark, update_single_zero, total]

example : total (lesion p0 deathSteps 0) ≠ 0 := by
  have h := JumpHold.path_eq_ctmcJumpChain (k := 0) (s := 0) holdRate_pos'
    (x := initial 5) (ω := deathSteps) (fun _ => zero_le_one) (by simp [JumpHold.jumpTime])
    (by simpa [JumpHold.jumpTime] using jumpTime_lt 0)
  change total (JumpHold.path _ (initial 5 : State 2) _ _) ≠ 0
  rw [h]
  simp [ctmcJumpChain, initial, mark, total_single]

end

end

end DomainsTest.Biology.CancerGenomics.CombinationTherapyResistance
