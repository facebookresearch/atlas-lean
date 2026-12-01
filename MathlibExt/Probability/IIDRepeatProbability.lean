/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.CardEmbedding
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Repeat probabilities for finite i.i.d. samples

The law of `k` independent samples from a finite PMF is a PMF on functions from `Fin k`.
Distinct outcomes are the injective functions; a repeat is the complementary event. The uniform
case counts embeddings and gives the exact distinctness probability, including the empty sample
and the case of more draws than available values.
-/

public section

open scoped BigOperators ENNReal

namespace PMF

variable {α : Type*} [Fintype α]

/-- The distribution of `k` independent draws from the probability mass function `p`. -/
noncomputable def iidTuple (p : PMF α) (k : ℕ) : PMF (Fin k → α) :=
  ofFintype (fun x => ∏ i, p (x i)) (by
    have hp : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    rw [← Fintype.sum_pow, hp, one_pow])

/-- The mass of a specified tuple is the product of its coordinate masses. -/
@[simp] theorem iidTuple_apply (p : PMF α) (k : ℕ) (x : Fin k → α) :
    p.iidTuple k x = ∏ i, p (x i) := by rw [iidTuple, ofFintype_apply]

/-- The probability that all `k` independent draws from `p` differ. -/
noncomputable def iidDistinctProbability (p : PMF α) (k : ℕ) : ℝ≥0∞ :=
  (p.iidTuple k).toOuterMeasure {x | Function.Injective x}

/-- The probability of equal values at two distinct positions among the `k` draws from `p`. -/
noncomputable def iidRepeatProbability (p : PMF α) (k : ℕ) : ℝ≥0∞ :=
  (p.iidTuple k).toOuterMeasure {x | ¬ Function.Injective x}

open scoped Classical in
/-- Distinctness probability sums the products of masses over injective tuples. -/
theorem iidDistinctProbability_eq_sum (p : PMF α) (k : ℕ) :
    p.iidDistinctProbability k =
      ∑ x ∈ Finset.univ.filter (fun x : Fin k → α => Function.Injective x), ∏ i, p (x i) := by
  classical
  rw [iidDistinctProbability, toOuterMeasure_apply_fintype, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Function.Injective x <;> simp [Set.indicator, hx]

/-- Distinct and repeated outcomes partition the probability of all tuples. -/
theorem iidDistinctProbability_add_iidRepeatProbability (p : PMF α) (k : ℕ) :
    p.iidDistinctProbability k + p.iidRepeatProbability k = 1 := by
  classical
  simp only [iidDistinctProbability, iidRepeatProbability, toOuterMeasure_apply_fintype,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ x, p.iidTuple k x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : Function.Injective x <;> simp [Set.indicator, hx]
    _ = 1 := by simpa only [tsum_fintype] using (p.iidTuple k).tsum_coe

/-- The probability of a repeat is one minus the probability of all distinct draws. -/
theorem iidRepeatProbability_eq_one_sub (p : PMF α) (k : ℕ) :
    p.iidRepeatProbability k = 1 - p.iidDistinctProbability k :=
  ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top
    ((add_comm _ _).trans (p.iidDistinctProbability_add_iidRepeatProbability k))

/-- Independent uniform draws from a nonempty finite type are uniform on the tuple type. -/
theorem iidTuple_uniformFintype (α : Type*) [Fintype α] [Nonempty α] (k : ℕ) :
    (uniformFintype α).iidTuple k = uniformFintype (Fin k → α) := by
  ext x
  simp only [iidTuple_apply, uniformFintype_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_pi_const, Nat.cast_pow, ENNReal.inv_pow]

/-- For uniform draws, the distinctness probability is the falling factorial divided by `n^k`,
where `n` is the number of values that can be drawn. -/
theorem iidDistinctProbability_uniformFintype (α : Type*) [Fintype α] [Nonempty α] (k : ℕ) :
    (uniformFintype α).iidDistinctProbability k =
      ((Fintype.card α).descFactorial k : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) ^ k := by
  classical
  have hc : Fintype.card {x : Fin k → α // Function.Injective x} =
      (Fintype.card α).descFactorial k := by
    rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin]
  rw [iidDistinctProbability, iidTuple_uniformFintype, toOuterMeasure_uniformFintype_apply]
  change (Fintype.card {x : Fin k → α // Function.Injective x} : ℝ≥0∞) /
    (Fintype.card (Fin k → α) : ℝ≥0∞) = _
  rw [hc, Fintype.card_pi_const, Nat.cast_pow]

end PMF
