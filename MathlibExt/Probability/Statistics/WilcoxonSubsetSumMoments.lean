/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Moments and symmetry of the null law of the Wilcoxon signed-rank statistic

For independent paired differences with continuous laws symmetric about `0` whose absolute values
are ranked without ties, the signs are independent fair coins. The signed-rank statistic is then
the sum `∑ j ∈ S, j` over the random subset `S` of `{1, …, n}` that collects the ranks of the
positive differences, and `S` is uniform. That identification of the law of the statistic is a
separate statement (`measureReal_signedRankStatistic_eq`) and is not proved here: this module
proves only facts about finite subsets, for the uniform measure on all subsets of `{1, …, n}`.

Adding or omitting one element `a` of a finite set changes the sum of a subset by `0` or `a`,
which turns the mean and the variance of the sum into recurrences in the size of the ground set.
Taking complements `S ↦ {1, …, n} \ S` is an involution of the subsets that sends the sum `t` to
`n (n + 1) / 2 - t`, which is the symmetry of the counts `c_n(t)`.

## References

* F. Wilcoxon, "Individual comparisons by ranking methods", Biometrics Bull. 1 (1945), 80–83.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments

/-- **Number of subsets with a given sum.** The number `c_n(t)` of subsets of `{1, …, n}` with
sum `t`. -/
def subsetSumCount (n t : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter
    fun S : Finset (Fin n) => (∑ j ∈ S, ((j : ℕ) + 1)) = t).card

section Moments

variable {α : Type*} (w : α → ℝ)

/-- The sum of the weights over all subsets of `s` is half of `2 ^ #s` times the total weight. -/
private lemma sum_powerset_sum (s : Finset α) :
    ∑ T ∈ s.powerset, ∑ j ∈ T, w j = 2 ^ s.card * (∑ j ∈ s, w j) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∀ T ∈ s.powerset, ∑ j ∈ insert a T, w j = w a + ∑ j ∈ T, w j := fun T hT =>
      Finset.sum_insert (fun h => ha (Finset.mem_powerset.mp hT h))
    rw [Finset.sum_powerset_insert ha, Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih,
      Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    ring

/-- The sum of the squared deviations of the subset sums from half the total weight. -/
private lemma sum_powerset_sq (s : Finset α) :
    ∑ T ∈ s.powerset, ((∑ j ∈ T, w j) - (∑ j ∈ s, w j) / 2) ^ 2 =
      2 ^ s.card * (∑ j ∈ s, w j ^ 2) / 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∀ T ∈ s.powerset, ∑ j ∈ insert a T, w j = w a + ∑ j ∈ T, w j := fun T hT =>
      Finset.sum_insert (fun h => ha (Finset.mem_powerset.mp hT h))
    have h2 : ∀ T ∈ s.powerset,
        ((∑ j ∈ T, w j) - (∑ j ∈ insert a s, w j) / 2) ^ 2 +
          ((∑ j ∈ insert a T, w j) - (∑ j ∈ insert a s, w j) / 2) ^ 2 =
        2 * ((∑ j ∈ T, w j) - (∑ j ∈ s, w j) / 2) ^ 2 + w a ^ 2 / 2 := by
      intro T hT
      rw [h1 T hT, Finset.sum_insert ha]
      ring
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib, Finset.sum_congr rfl h2,
      Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha]
    simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    ring

end Moments

private lemma sum_fin_succ (n : ℕ) :
    ∑ j : Fin n, (((j : ℕ) : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_fin_sq (n : ℕ) :
    ∑ j : Fin n, (((j : ℕ) : ℝ) + 1) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_fin_nat (n : ℕ) : ∑ j : Fin n, ((j : ℕ) + 1) = n * (n + 1) / 2 := by
  have h : 2 * ∑ j : Fin n, ((j : ℕ) + 1) = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  omega

/-- **Moments and symmetry of the null law.** For every `n`, the law
`t ↦ c_n(t) / 2ⁿ` of `∑_{j = 1}^n j B_j` has mean `n(n + 1)/4`, variance `n(n + 1)(2n + 1)/24`,
and is symmetric about its mean: `c_n(t) = c_n(n(n + 1)/2 - t)` for `t ≤ n(n + 1)/2`. Means and
variances are taken over the subsets `S` of `{1, …, n}`, each with probability `1 / 2ⁿ`.

Sources: F. Wilcoxon, "Individual comparisons by ranking methods", Biometrics Bull. 1 (1945) 80–83;
the moments are derived. -/
public theorem subsetSum_moments_symm (n : ℕ) :
    (∑ S : Finset (Fin n), ((∑ j ∈ S, ((j : ℕ) + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ n = n * (n + 1) / 4 ∧
      (∑ S : Finset (Fin n), (((∑ j ∈ S, ((j : ℕ) + 1) : ℕ) : ℝ) - n * (n + 1) / 4) ^ 2) /
          (2 : ℝ) ^ n = n * (n + 1) * (2 * n + 1) / 24 ∧
      ∀ t, t ≤ n * (n + 1) / 2 → subsetSumCount n t = subsetSumCount n (n * (n + 1) / 2 - t) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := sum_powerset_sum (fun j : Fin n => (((j : ℕ) : ℝ) + 1)) Finset.univ
    rw [Finset.powerset_univ, sum_fin_succ] at h
    push_cast
    rw [h, Finset.card_univ, Fintype.card_fin]
    field_simp
    ring
  · have h := sum_powerset_sq (fun j : Fin n => (((j : ℕ) : ℝ) + 1)) Finset.univ
    rw [Finset.powerset_univ, sum_fin_succ, sum_fin_sq] at h
    push_cast
    rw [Finset.card_univ, Fintype.card_fin] at h
    have e : ∀ S : Finset (Fin n),
        ((∑ j ∈ S, (((j : ℕ) : ℝ) + 1)) - ↑n * (↑n + 1) / 2 / 2) =
          ((∑ j ∈ S, (((j : ℕ) : ℝ) + 1)) - ↑n * (↑n + 1) / 4) := fun S => by ring
    simp only [e] at h
    rw [h]
    field_simp
    ring
  · intro t ht
    unfold subsetSumCount
    have hN := sum_fin_nat n
    refine Finset.card_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      have := Finset.sum_compl_add_sum S (fun j : Fin n => ((j : ℕ) + 1))
      omega
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      have := Finset.sum_compl_add_sum S (fun j : Fin n => ((j : ℕ) + 1))
      omega
    · intro S _
      simp
    · intro S _
      simp

end MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments
