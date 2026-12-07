/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FiniteStateChannel

open InformationTheory
open scoped ENNReal

noncomputable section

private def delay : FiniteStateChannel Bool Bool Bool where
  initial := false
  step x s := PMF.pure (s, x)

private def word₀ : Fin 0 → Bool := Fin.elim0

private def word₁ (b : Bool) : Fin 1 → Bool := Fin.snoc word₀ b

private def word₂ (a b : Bool) : Fin 2 → Bool := Fin.snoc (word₁ a) b

private theorem snoc₁_zero (ys : Fin 0 → Bool) (b : Bool) :
    Fin.snoc (α := fun _ : Fin 1 => Bool) ys b 0 = b := by
  rw [show (0 : Fin 1) = Fin.last 0 from Subsingleton.elim _ _, Fin.snoc_last]

-- The second output is the first input, not the second input or the original state.
example : delay.blockFrom false (word₂ true false) = PMF.pure (word₂ false true, false) := by
  rw [FiniteStateChannel.blockFrom_succ]
  simp only [word₂, Fin.init_snoc, Fin.snoc_last]
  rw [FiniteStateChannel.blockFrom_succ]
  simp [word₁, word₀, delay, snoc₁_zero, PMF.pure_bind, PMF.pure_map]

-- Changing only the initial state changes the first output but leaves the restored state alone.
example : delay.outputFrom true (word₂ true false) = PMF.pure (word₂ true true) := by
  unfold FiniteStateChannel.outputFrom
  rw [FiniteStateChannel.blockFrom_succ]
  simp only [word₂, Fin.init_snoc, Fin.snoc_last]
  rw [FiniteStateChannel.blockFrom_succ]
  simp [word₁, word₀, delay, snoc₁_zero, PMF.pure_bind, PMF.pure_map]

private def constantDecoder : FiniteStateChannel.Code Bool Bool Bool 1 1 where
  encode m _ := word₁ (decide (m = 1))
  decode _ _ := 0

-- The two messages contribute one success and one error, all under the actual output law.
example : delay.averageErrorFrom false constantDecoder = 1 / 2 := by
  classical
  unfold FiniteStateChannel.averageErrorFrom
  rw [Fin.sum_univ_two]
  norm_num [constantDecoder, PMF.map_const, Function.const_def, PMF.pure_apply]

private def identityChannel : FiniteStateChannel Bool Bool Unit where
  initial := ()
  step x _ := PMF.pure (x, ())

-- A one-state deterministic transition factors into its two true marginals.
example : identityChannel.IsProductForm := by
  intro x s y t
  cases s
  cases t
  by_cases h : y = x <;> simp [identityChannel, PMF.pure_map, PMF.pure_apply, h]

private def identityCode : FiniteStateChannel.Code Bool Bool Unit 1 1 where
  encode m _ := word₁ (decide (m = 1))
  decode y _ := if y (Fin.last 0) then 1 else 0

-- With the same input words, a one-state noiseless channel can decode both messages.
example : identityChannel.averageErrorFrom () identityCode = 0 := by
  classical
  unfold FiniteStateChannel.averageErrorFrom
  rw [Fin.sum_univ_two]
  norm_num [identityCode, identityChannel, FiniteStateChannel.outputFrom,
    FiniteStateChannel.blockFrom_succ, word₁, word₀, snoc₁_zero, PMF.pure_bind, PMF.pure_map,
    PMF.pure_apply]

example (C : FiniteStateChannel Bool Bool Bool) : ¬ C.AchievableFrom C.initial 0 := by
  intro h
  exact (lt_irrefl 0) h.1

-- After any nonempty input word the delay channel stores the last input deterministically.
private theorem delay_state_succ {n : ℕ} (s : Bool) (x : Fin (n + 1) → Bool) :
    delay.stateFrom s x = PMF.pure (x (Fin.last n)) := by
  rw [FiniteStateChannel.stateFrom, FiniteStateChannel.blockFrom_succ, PMF.map_bind]
  simp [delay, PMF.pure_map, PMF.bind_const]

-- The same bound works for all words and all pairs of starting states once `n ≥ 1`.
example : delay.Indecomposable := by
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  intro x s t u
  cases n with
  | zero => omega
  | succ n =>
    rw [delay_state_succ, delay_state_succ, sub_self, abs_zero]
    exact hε.le

-- An impossible output has zero information density, including when its marginal is zero.
example : delay.informationDensityFrom false (PMF.pure (word₁ true))
    (word₁ true) (word₁ true) = 0 := by
  have ho : delay.outputFrom false (word₁ true) = PMF.pure (word₁ false) := by
    rw [FiniteStateChannel.outputFrom, FiniteStateChannel.blockFrom_succ]
    simp [word₁, word₀, delay, snoc₁_zero, PMF.pure_bind, PMF.pure_map]
  have hne : word₁ true ≠ word₁ false := by
    intro h
    have hc : word₁ true (Fin.last 0) = word₁ false (Fin.last 0) := congrFun h _
    simp only [word₁, Fin.snoc_last] at hc
    cases hc
  simp [FiniteStateChannel.informationDensityFrom, ho, PMF.pure_apply, hne]

-- A zero-length block gives zero normalization and absolute deviation exactly one.
example : identityChannel.normalizedBlockCapacityFrom () 0 = 0 := by
  simp [FiniteStateChannel.normalizedBlockCapacityFrom]

example : identityChannel.densityTailFrom () (PMF.pure word₀) (1 / 2) = 1 := by
  unfold FiniteStateChannel.densityTailFrom
  have hc : identityChannel.normalizedBlockCapacityFrom () 0 = 0 := by
    simp [FiniteStateChannel.normalizedBlockCapacityFrom]
  simp only [hc, ENNReal.toReal_zero, mul_zero, div_zero, zero_sub, abs_neg, abs_one]
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  simp only [hhalf, decide_true]
  change (((identityChannel.jointFrom () (PMF.pure word₀)).map
    (Function.const _ true)) true).toReal = 1
  rw [PMF.map_const, PMF.pure_apply_self, ENNReal.toReal_one]

private abbrev BitWord := Fin 1 → Bool

private theorem card_bitWord : Fintype.card BitWord = 2 := by
  simp [BitWord]

private def fairInput : PMF BitWord :=
  PMF.ofFintype (fun _ => 1 / 2) (by
    rw [Finset.sum_const, Finset.card_univ, card_bitWord, two_nsmul, ← two_mul, mul_comm]
    exact ENNReal.div_mul_cancel (by norm_num) (by simp))

private theorem fairInput_apply (x : BitWord) : fairInput x = 1 / 2 := rfl

private theorem identity_output_one (x : BitWord) :
    identityChannel.outputFrom () x = PMF.pure x := by
  rw [FiniteStateChannel.outputFrom, FiniteStateChannel.blockFrom_succ,
    FiniteStateChannel.blockFrom_zero, PMF.pure_bind]
  simp only [identityChannel, PMF.pure_map]
  have hinit : (Fin.elim0 : Fin 0 → Bool) = Fin.init x := by
    funext i
    exact Fin.elim0 i
  rw [hinit, Fin.snoc_init_self]

private theorem identity_joint_one (p : PMF BitWord) :
    identityChannel.jointFrom () p = p.map (fun x => (x, x)) := by
  rw [FiniteStateChannel.jointFrom]
  simp_rw [identity_output_one, PMF.pure_map]
  rfl

-- Each diagonal word pair has exactly half the joint mass; crossed words have none.
example (x : BitWord) : identityChannel.jointFrom () fairInput (x, x) = 1 / 2 := by
  rw [FiniteStateChannel.jointFrom_apply, identity_output_one, PMF.pure_apply_self,
    mul_one, fairInput_apply]

example (x y : BitWord) (hne : x ≠ y) : identityChannel.jointFrom () fairInput (x, y) = 0 := by
  rw [FiniteStateChannel.jointFrom_apply, identity_output_one,
    PMF.pure_apply_of_ne _ _ (Ne.symm hne), mul_zero]

private theorem density_one (x : BitWord) :
    identityChannel.informationDensityFrom () fairInput x x = 1 := by
  rw [FiniteStateChannel.informationDensityFrom, identity_output_one, PMF.pure_apply_self,
    identity_joint_one, PMF.map_comp]
  change Real.logb 2 ((1 : ℝ≥0∞).toReal / ((fairInput.map id) x).toReal) = 1
  rw [PMF.map_id, fairInput_apply, ENNReal.toReal_one, ENNReal.toReal_div]
  norm_num [Real.logb_self_eq_one]

private theorem identity_mi_one (p : PMF BitWord) :
    identityChannel.blockMutualInformationFrom () p = shannonEntropy p := by
  rw [FiniteStateChannel.blockMutualInformationFrom, identity_joint_one, finiteMutualInformation_eq]
  simp only [PMF.map_comp]
  change shannonEntropy (p.map id) + shannonEntropy (p.map id) -
    shannonEntropy (p.map (fun x => (x, x))) = shannonEntropy p
  have hi : Function.Injective (fun x : BitWord => (x, x)) := fun _ _ h => congrArg Prod.fst h
  rw [PMF.map_id, shannonEntropy_map_of_injective p _ hi]
  ring

private theorem crossEntropy_fair (p : PMF BitWord) : crossEntropy p fairInput = 1 := by
  have hs : surprisal (1 / 2) = 1 := by
    rw [surprisal_of_ne_zero (by norm_num)]
    have hhalf : ((1 / 2 : ℝ≥0∞).toReal) = (2 : ℝ)⁻¹ := by
      norm_num [ENNReal.toReal_div]
    rw [hhalf, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), neg_neg]
    simp
  simp only [crossEntropy, fairInput_apply, hs, mul_one]
  simpa only [tsum_fintype] using p.tsum_coe

-- Gibbs' inequality bounds every input by one bit, and the fair input attains it.
private theorem identity_capacity_one : identityChannel.normalizedBlockCapacityFrom () 1 = 1 := by
  let : MeasurableSpace BitWord := ⊤
  let : MeasurableSingletonClass BitWord := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  simp only [FiniteStateChannel.normalizedBlockCapacityFrom, Nat.cast_one, div_one, identity_mi_one]
  apply le_antisymm
  · refine iSup_le fun p => ?_
    rw [← crossEntropy_fair p]
    exact shannonEntropy_le_crossEntropy p fairInput
  · have hc := (crossEntropy_eq_shannonEntropy_iff fairInput fairInput).2 rfl
    rw [← crossEntropy_fair fairInput, hc]
    exact le_iSup (fun p : PMF BitWord => ENNReal.ofReal (shannonEntropy p)) fairInput

-- Under the joint law only diagonal pairs are sampled, and their density reaches the supremum.
example (γ : ℝ) (hγ : 0 < γ) : identityChannel.densityTailFrom () fairInput γ = 0 := by
  unfold FiniteStateChannel.densityTailFrom
  rw [identity_capacity_one, identity_joint_one, PMF.map_comp]
  simp only [Function.comp_def, density_one, Nat.cast_one, ENNReal.toReal_one, mul_one, div_one,
    sub_self, abs_zero, not_lt_of_ge hγ.le, decide_false]
  change ((fairInput.map (Function.const _ false)) true).toReal = 0
  rw [PMF.map_const]
  simp [PMF.pure_apply]

#print axioms FiniteStateChannel.blockFrom_succ_apply
#print axioms FiniteStateChannel.capacity
#print axioms FiniteStateChannel.InformationStable
