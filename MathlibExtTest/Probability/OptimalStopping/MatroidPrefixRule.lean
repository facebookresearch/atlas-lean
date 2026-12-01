/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OptimalStopping.MatroidPrefixRule

/-!
# Tests for matroid prefix rules

These examples use the public interface from a plain import. They exercise a measurable
weight-based rule, causality and irrevocability, separate samples, the hidden-vector mask,
the secretary training boundary, and the offline comparator.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MatroidPrefix.Test

noncomputable section

private def positive (x : ℝ) : Bool := if 0 < x then true else false

private theorem measurable_positive : Measurable positive :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

private def positiveRule {n : ℕ} {Seed Side : Type*} [MeasurableSpace Seed]
    [MeasurableSpace Side] : PrefixRule n Seed Side where
  decide _ _ _ p := positive (Prefix.current p).2
  measurable_decide k := by
    have h : Measurable (fun x : Seed × (Side × Prefix n k) => (Prefix.current x.2.2).2) :=
      measurable_snd.comp ((measurable_pi_apply (Fin.last k.val)).comp
        (measurable_snd.comp measurable_snd))
    exact measurable_positive.comp h

private def currentWeightRule : PrefixRule 3 (Fin 1) Unit := positiveRule
private def order : ArrivalOrder 3 := Equiv.refl _
private def changedOrder : ArrivalOrder 3 := Equiv.swap 1 2
private def weights : Weights 3 := fun _ => 1
private def changedWeights : Weights 3 := fun e => if e = 0 then 1 else 1000000

-- Both the order and the weights change after the first arrival.
private theorem sameFirstArrival (k : Fin 3) (hk : k.val < 1) :
    (order k, weights (order k)) = (changedOrder k, changedWeights (changedOrder k)) := by
  have hk0 : k = 0 := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.zero_le _))
  subst k
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  simp [order, changedOrder, Equiv.swap_apply_of_ne_of_ne h01 h02, weights, changedWeights]

example : SamePrefix 1 order changedOrder :=
  fun k hk => congrArg Prod.fst (sameFirstArrival k hk)

private theorem sameAcceptedPrefix : currentWeightRule.acceptedThrough 0 () weights order 1 =
    currentWeightRule.acceptedThrough 0 () changedWeights changedOrder 1 :=
  currentWeightRule.acceptedThrough_congr 0 () sameFirstArrival

example : (0 : Fin 3) ∈ currentWeightRule.acceptedThrough 0 () changedWeights changedOrder 3 := by
  have h : (0 : Fin 3) ∈ currentWeightRule.acceptedThrough 0 () weights order 1 := by
    rw [PrefixRule.mem_acceptedThrough]
    change (0 : ℕ) < 1 ∧ positive 1 = true
    simp [positive]
  have h' : (0 : Fin 3) ∈
      currentWeightRule.acceptedThrough 0 () changedWeights changedOrder 1 := by
    rw [← sameAcceptedPrefix]
    exact h
  exact currentWeightRule.acceptedThrough_mono 0 () changedWeights changedOrder
    (by decide : 1 ≤ 3) h'

private def sampleRule : OneSampleRule 3 1 where
  decide _ _ s _ := positive (s 0)
  measurable_decide _ := measurable_positive.comp
    ((measurable_pi_apply (0 : Fin 3)).comp (measurable_fst.comp measurable_snd))

private def bitOn : BitSeed 1 := fun _ => true

-- The side vector is not reconstructed from the actual weights.
example : sampleRule.decisionAt bitOn (fun _ => 0) weights order 0 = false ∧
    sampleRule.decisionAt bitOn weights (fun _ => 0) order 0 = true := by
  simp [PrefixRule.decisionAt, sampleRule, weights, positive]

private def hiddenRule : HiddenRule 3 1 where
  mask r := if r 0 then {0} else {1}
  core := sampleRule

example : hiddenRule.observed bitOn changedWeights 2 = 0 := by
  apply HiddenRule.observed_of_not_mem
  change (2 : Fin 3) ∉ ({0} : Finset (Fin 3))
  decide

example : hiddenRule.observed bitOn changedWeights 0 = 1 := by
  rw [hiddenRule.observed_of_mem bitOn changedWeights (e := 0) (by simp [hiddenRule, bitOn])]
  simp [changedWeights]

-- The core votes yes, but the observed label is excluded and an unobserved label is allowed.
example : (0 : Fin 3) ∉ hiddenRule.acceptedThrough bitOn weights order 3 ∧
    (2 : Fin 3) ∈ hiddenRule.acceptedThrough bitOn weights order 3 := by
  constructor
  · intro h
    exact ((hiddenRule.mem_acceptedThrough bitOn weights order 3 0).mp h).2.1
      (by simp [hiddenRule, bitOn])
  · rw [HiddenRule.mem_acceptedThrough]
    refine ⟨by decide, by decide, ?_⟩
    change positive (hiddenRule.observed bitOn weights 0) = true
    rw [hiddenRule.observed_of_mem bitOn weights (e := 0) (by simp [hiddenRule, bitOn])]
    simp [weights, positive]

private def secretary : SecretaryRule 3 4 where
  trainingLength := id
  core := positiveRule

-- With training length one, ranks zero and one lie on opposite sides of the boundary.
example : (0 : Fin 3) ∉ secretary.acceptedThrough 1 weights order 2 ∧
    (1 : Fin 3) ∈ secretary.acceptedThrough 1 weights order 2 := by
  constructor
  · intro h
    exact (by decide : ¬ (1 : ℕ) ≤ 0) ((secretary.mem_acceptedThrough 1 weights order 2 0).mp h).2.1
  · rw [SecretaryRule.mem_acceptedThrough]
    refine ⟨by decide, by decide, ?_⟩
    change positive 1 = true
    simp [positive]

example : (0 : Fin 3) ∈ secretary.acceptedThrough 0 weights order 1 := by
  rw [SecretaryRule.mem_acceptedThrough]
  refine ⟨by decide, by decide, ?_⟩
  change positive 1 = true
  simp [positive]

example : secretary.acceptedThrough 3 weights order 3 = ∅ := by
  ext e
  refine iff_of_false (fun he => ?_) (by simp)
  obtain ⟨hBefore, hAfter, _⟩ := (secretary.mem_acceptedThrough 3 weights order 3 e).mp he
  exact (Nat.not_lt_of_ge hAfter) hBefore

-- Retain the uniform reference's first label, but sort the remaining two in the actual order.
private def sortedTailOrder (σ : ArrivalOrder 3) : ArrivalOrder 3 :=
  if σ 1 ≤ σ 2 then σ else changedOrder.trans σ

private theorem sortedTail_first (σ : ArrivalOrder 3) : sortedTailOrder σ 0 = σ 0 := by
  have h : changedOrder 0 = 0 := (congrArg Prod.fst (sameFirstArrival 0 (by decide))).symm
  unfold sortedTailOrder
  split <;> simp [h]

private theorem sortedTail_le (σ : ArrivalOrder 3) : sortedTailOrder σ 1 ≤ sortedTailOrder σ 2 := by
  have h₁ : changedOrder 1 = 2 := Equiv.swap_apply_left 1 2
  have h₂ : changedOrder 2 = 1 := Equiv.swap_apply_right 1 2
  unfold sortedTailOrder
  split
  · assumption
  · simpa [h₁, h₂] using le_of_not_ge ‹¬ σ 1 ≤ σ 2›

private instance : IsProbabilityMeasure (uniformArrivalLaw 3) where
  measure_univ := by
    rw [uniformArrivalLaw, Measure.uniformOfFinset_apply]
    simp [Fintype.card_perm, ENNReal.div_self, Nat.factorial_ne_zero]

-- The experiment allows the actual order to depend on the reference.
example : secretary.Experiment (uniformArrivalLaw 3) (PMF.pure 1) (fun _ => 1) id
    sortedTailOrder := by
  refine ⟨measurable_const, measurable_id, measurable_of_countable _, ?_, Measure.map_id, ?_, ?_⟩
  · simp [PMF.toMeasure_pure]
  · exact indepFun_const_left 1 id
  · filter_upwards with σ k hk
    have hk0 : k = 0 := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.zero_le _))
    subst k
    exact (sortedTail_first σ).symm

-- At a reference with a decreasing suffix, the actual order differs beyond training.
example : sortedTailOrder changedOrder 1 ≠ changedOrder 1 := by
  have h : ¬ changedOrder 1 ≤ changedOrder 2 := by decide
  rw [sortedTailOrder, ite_eq_right h]
  decide

-- This decreasing order has positive uniform mass, but is never an actual order.
example : Measure.map sortedTailOrder (uniformArrivalLaw 3) ≠ uniformArrivalLaw 3 := by
  have hc : ¬ changedOrder 1 ≤ changedOrder 2 := by decide
  have hEmpty : sortedTailOrder ⁻¹' {changedOrder} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro σ h
    have hEq : sortedTailOrder σ = changedOrder := h
    exact hc (hEq ▸ sortedTail_le σ)
  intro h
  have he := congrArg (fun ν : Measure (ArrivalOrder 3) => ν {changedOrder}) h
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hEmpty,
    measure_empty, uniformArrivalLaw,
    Measure.uniformOfFinset_apply_singleton_of_mem (by simp)] at he
  exact (by simp : (↑(Finset.univ : Finset (ArrivalOrder 3)).card : ℝ≥0∞)⁻¹ ≠ 0) he.symm

private def rejectRule : OneSampleRule 3 1 where
  decide _ _ _ _ := false
  measurable_decide _ := measurable_const

example (M : Matroid (Fin 3)) (hE : M.E = Set.univ) : OneSampleRule.Feasible rejectRule M := by
  refine ⟨hE, ?_⟩
  intro r s w π t _ _
  have hEmpty : rejectRule.acceptedThrough r s w π t = ∅ := by
    ext e
    simp [PrefixRule.decisionAt, rejectRule]
  simp [hEmpty]

example (M : Matroid (Fin 0)) (w : Weights 0) : offlineOptimum M w = 0 := by
  obtain ⟨I, _, hI⟩ := exists_weight_eq_offlineOptimum M w
  have hEmpty : I = ∅ := by
    ext e
    exact Fin.elim0 e
  subst I
  simpa [weight] using hI.symm

example (M : Matroid (Fin 1)) (hI : M.Indep (({0} : Finset (Fin 1)) : Set (Fin 1))) :
    5 ≤ offlineOptimum M (fun _ => 5) := by
  simpa [weight] using weight_le_offlineOptimum (fun _ => 5) hI

end

end MatroidPrefix.Test
