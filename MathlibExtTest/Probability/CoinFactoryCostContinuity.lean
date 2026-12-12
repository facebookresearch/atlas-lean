/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoinFactoryCostContinuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Sharpness with an adaptive flip count

Accept on the first head and otherwise inspect a second bit. The exact second-bit cost,
not the depth cap, determines the slope from zero bias. Also consider the rule which
never gives up on waiting for its first head.
-/

noncomputable section

namespace MathlibExtTest.CoinFactoryCostContinuity

open ProbabilityTheory ProbabilityTheory.CoinCost MeasureTheory Set Filter
open scoped ENNReal unitInterval Topology

private abbrev P (p : unitInterval) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p
private def two : Rule where
  inspect
    | 0, _ => none
    | 1, w => if w 0 then some true else none
    | n + 2, w => some (w 0 || w 1)
  keep n x b h := by
    cases n with
    | zero => simp at h
    | succ n => cases n with
      | zero => cases h0 : x 0 <;> simp_all
      | succ n => simpa using h

private lemma tails (p : unitInterval) (n : ℕ) :
    P p {x : ℕ → Bool | ∀ i < n, x i = false} = ENNReal.ofReal (1 - (p : ℝ)) ^ n := by
  have eq : {x : ℕ → Bool | ∀ i < n, x i = false} =
      (↑(Finset.range n) : Set ℕ).pi (fun _ ↦ ({false} : Set Bool)) := by ext; simp
  rw [eq, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
  have e : bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]; simp
  simp [e]

private lemma two_cost (p : unitInterval) : cost two p = 1 + ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [cost, tsum_eq_sum (s := Finset.range 2) (fun n hn ↦ ?_)]
  · have e : {x : ℕ → Bool | two.inspect 1 (fun j ↦ x j) = none} = {x | ∀ i < 1, x i = false} := by
      ext x; cases h : x 0 <;> simp [two, h]
    rw [Finset.sum_range_succ, Finset.sum_range_one, e, tails]; simp [two]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by
      simpa only [Finset.mem_range, not_lt] using hn)
    rw [Nat.add_comm]; simp [two]

private lemma two_mean (p : unitInterval) : response two p = 1 - (1 - (p : ℝ)) ^ 2 := by
  let A := {x : ℕ → Bool | ∀ i < 2, x i = false}
  have e : (⋃ n, {x : ℕ → Bool | two.inspect n (fun i ↦ x i) = some true}) = Aᶜ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, A]
    constructor
    · rintro ⟨n, h⟩ all; cases n with
      | zero => simp [two] at h
      | succ n => cases n with
        | zero => simp [two, all 0 (by decide)] at h
        | succ n => simp [two, all 0 (by decide), all 1 (by decide)] at h
    · intro h; refine ⟨2, ?_⟩; cases e : x 0 <;> cases f : x 1 <;> simp_all [two]; exfalso
      obtain ⟨i, hi, v⟩ := h; interval_cases i <;> simp_all
  have m : MeasurableSet A := by
    rw [show A = (↑(Finset.range 2) : Set ℕ).pi (fun _ ↦ ({false} : Set Bool)) by ext; simp [A]]
    exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ ↦ measurableSet_singleton _)
  rw [response, e, probReal_compl_eq_one_sub m]
  change 1 - (P p A).toReal = _; rw [show P p A = _ from tails p 2]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]

-- At q>0 the lower of the two expected costs is 2-q, strictly less than two.
example (q : unitInterval) :
    ENNReal.ofReal |response two q - response two 0| =
      edist q 0 * min (cost two q) (cost two 0) := by
  rw [two_mean, two_mean, two_cost, two_cost, edist_dist, Subtype.dist_eq, Real.dist_eq]
  simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl,
    sub_zero, one_pow, sub_self, ENNReal.ofReal_one]
  have q0 := q.property.1; have q1 := q.property.2
  have z : 0 ≤ 1 - (1 - (q : ℝ)) ^ 2 := by nlinarith [mul_nonneg q0 (sub_nonneg.mpr q1)]
  have small : ENNReal.ofReal (1 - (q : ℝ)) ≤ 1 :=
    (ENNReal.ofReal_le_ofReal (sub_le_self 1 q0)).trans_eq ENNReal.ofReal_one
  rw [min_eq_left (add_le_add le_rfl small), abs_of_nonneg z, abs_of_nonneg q0]
  have c : 1 + ENNReal.ofReal (1 - (q : ℝ)) = ENNReal.ofReal (1 + (1 - (q : ℝ))) := by
    rw [ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr q1), ENNReal.ofReal_one]
  rw [c, ← ENNReal.ofReal_mul q0]; congr 1; ring

private def waitHead : Rule where
  inspect n w := if ∃ i : Fin n, w i = true then some true else none
  keep n x b h := by
    split at h
    · next hit => obtain ⟨i, hi⟩ := hit; rw [ite_eq_left ⟨i.castSucc, hi⟩]; exact h
    · contradiction

private lemma noHead (p : unitInterval) (n : ℕ) :
    P p {x : ℕ → Bool | waitHead.inspect n (fun i ↦ x i) = none} =
      ENNReal.ofReal (1 - (p : ℝ)) ^ n := by
  convert tails p n using 2; ext x; simp [waitHead, Fin.exists_iff]

private lemma wait_cost (p : unitInterval) : cost waitHead p = (ENNReal.ofReal (p : ℝ))⁻¹ := by
  rw [cost]; change (∑' n, P p _) = _
  simp_rw [noHead p]; rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr p.property.2), sub_sub_cancel]

private lemma wait_response {p : unitInterval} (hp : 0 < (p : ℝ)) : response waitHead p = 1 := by
  let E := {x : ℕ → Bool | ∀ i, x i = false}
  have e : (⋃ n, {x : ℕ → Bool | waitHead.inspect n (fun i ↦ x i) = some true}) = Eᶜ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, E]; constructor
    · rintro ⟨n, h⟩ all; simp [waitHead, all] at h
    · intro h; push Not at h; obtain ⟨i, hi⟩ := h; refine ⟨i + 1, ?_⟩
      exact ite_eq_left ⟨⟨i, Nat.lt_succ_self _⟩, by simpa using hi⟩
  have small : ENNReal.ofReal (1 - (p : ℝ)) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; linarith
  have prob : P p E = 0 := nonpos_iff_eq_zero.mp (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one small) (fun n ↦ by
    rw [← tails p]; exact measure_mono (fun x h i _ ↦ h i)))
  have m : MeasurableSet E := by
    rw [show E = ⋂ i : ℕ, Function.eval i ⁻¹' {false} by ext; simp [E]]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i (measurableSet_singleton _)
  rw [response, e, probReal_compl_eq_one_sub m]; change 1 - (P p E).toReal = _; simp [prob]

private lemma wait_zero : response waitHead 0 = 0 := by
  have yes0 : ∀ n, P 0 {x : ℕ → Bool | waitHead.inspect n (fun i ↦ x i) = some true} = 0 := by
    intro n; have h := noHead (0 : unitInterval) n
    have m : Measurable (fun x : ℕ → Bool ↦ decide (∃ i : Fin n, x i = true)) :=
      (measurable_of_countable (fun w : Fin n → Bool ↦ decide (∃ i, w i = true))).comp
      (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ))
    have A : MeasurableSet {x : ℕ → Bool | waitHead.inspect n (fun i ↦ x i) = none} := by
      convert m (measurableSet_singleton false) using 1; ext x; simp [waitHead]
    rw [show {x : ℕ → Bool | waitHead.inspect n (fun i ↦ x i) = some true} =
      {x : ℕ → Bool | waitHead.inspect n (fun i ↦ x i) = none}ᶜ by ext; simp [waitHead],
      prob_compl_eq_one_sub A, h]; simp
  rw [response, measureReal_def]; exact (measure_iUnion_null yes0) ▸ ENNReal.toReal_zero

-- An unbounded rule with genuinely unequal endpoint costs, and equality in the bound.
example (p : unitInterval) (hp : 0 < (p : ℝ)) :
    cost waitHead 0 = ∞ ∧ cost waitHead p = (ENNReal.ofReal (p : ℝ))⁻¹ ∧
    ENNReal.ofReal |response waitHead p - response waitHead 0| =
      edist p 0 * min (cost waitHead p) (cost waitHead 0) := by
  rw [wait_cost, wait_cost, wait_response hp, wait_zero, edist_dist, Subtype.dist_eq, Real.dist_eq];
  simp [abs_of_nonneg hp.le,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]

-- An exact square-root factory would have to spend at least 1/sqrt(p) at each positive bias.
-- This uses only its acceptance probabilities, not any implementation of that factory.
example (R : Rule) (f : ∀ p, response R p = Real.sqrt (p : ℝ)) (p : unitInterval)
    (hp : 0 < (p : ℝ)) : ENNReal.ofReal (1 / Real.sqrt (p : ℝ)) ≤ cost R p := by
  by_cases inf : cost R p = ∞
  · simp [inf]
  have b := (finite_cost_at R p inf).1 0
  simp only [f, show ((0 : unitInterval) : ℝ) = 0 from rfl, Real.sqrt_zero, zero_sub, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hp.le] at b
  have pos := Real.sqrt_pos.mpr hp
  rw [← ENNReal.ofReal_toReal inf, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    div_le_iff₀ pos]
  by_contra! low
  have contradiction := mul_lt_mul_of_pos_left low pos
  nlinarith only [b, contradiction, Real.sq_sqrt hp.le,
    congrArg (fun x : ℝ ↦ x * (cost R p).toReal) (Real.sq_sqrt hp.le)]

-- Both rules always read exactly two coins here, but the second pair of flips is relevant
-- to the coupling only when the first paired bits matched.
private def exactlyTwo : Rule where
  inspect n w := if h : 2 ≤ n then some (w ⟨1, h⟩) else none
  keep n x b h := by
    split at h
    · next hn => rw [dite_eq_left (by omega : 2 ≤ n + 1)]; exact h
    · contradiction

example (p q : unitInterval) : matchedCost exactlyTwo p q = 1 + (1 - edist p q) := by
  let U := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)
  -- Use the defining common-prefix exposures at depths zero and one.
  rw [matchedCost]
  rw [tsum_eq_sum (s := Finset.range 2) (fun n hn ↦ ?_)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    change U {u | (∀ j < 0, decide (u j ≤ p) = decide (u j ≤ q)) ∧ _} +
      U {u | (∀ j < 1, decide (u j ≤ p) = decide (u j ≤ q)) ∧ _} = _
    congr 1
    · rw [show {u : ℕ → unitInterval | (∀ j < 0, decide (u j ≤ p) = decide (u j ≤ q)) ∧
        exactlyTwo.inspect 0 (fun i ↦ decide (u i ≤ p)) = none} = Set.univ by
          ext; simp [exactlyTwo]]
      exact measure_univ
    · have eq : {u : ℕ → unitInterval | (∀ j < 1, decide (u j ≤ p) = decide (u j ≤ q)) ∧
          exactlyTwo.inspect 1 (fun i ↦ decide (u i ≤ p)) = none} =
          Function.eval 0 ⁻¹' (Set.uIoc p q)ᶜ := by
        ext u; rcases le_total p q with h | h
        · simp [exactlyTwo, Set.uIoc_of_le h]; grind
        · simp [exactlyTwo, Set.uIoc_of_ge h]; grind
      have mp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval)) 0
      rw [eq, mp.measure_preimage measurableSet_uIoc.compl.nullMeasurableSet,
        prob_compl_eq_one_sub measurableSet_uIoc, unitInterval.volume_uIoc, edist_comm]
  · have h : 2 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
    apply measure_mono_null (t := ∅) _ measure_empty; rintro u ⟨_, v⟩
    change exactlyTwo.inspect n _ = none at v; simp [exactlyTwo, h] at v

end MathlibExtTest.CoinFactoryCostContinuity
