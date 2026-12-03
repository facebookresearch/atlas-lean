/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.RenyiEntropyMajorization
import Mathlib.Tactic.NormNum

/-! # Regression checks for the Rényi entropy bounds given the most frequent allele

The frequency vector `(2/5, 3/10, 3/10, 0, …)` with at most four alleles, which is neither the
greedy nor the even vector, so that its Rényi entropies lie strictly between the bounds; the
bounds `log 2` and `log (8/3)` of order `2` for the largest frequency `1/2` and three alleles;
the boundary case `M = 1/4` with four alleles, where the greedy vector vanishes from index `4`
and has Rényi entropy `log 4`, and where the even vector attains the upper bound; and the two
statements with no bound on the number of alleles. -/

namespace DomainsTest.Biology.PopulationGenetics.RenyiEntropyMajorization

open Domains.Biology.PopulationGenetics.RenyiEntropyMajorization

/-- `⌊1/(2/5)⌋ = 2` and `⌈1/(2/5)⌉ = 3`. -/
lemma floor_ceil_two_fifths : ⌊1 / (2 / 5 : ℝ)⌋ = 2 ∧ ⌈1 / (2 / 5 : ℝ)⌉ = 3 :=
  ⟨Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩, Int.ceil_eq_iff.2 ⟨by norm_num, by norm_num⟩⟩

/-- The vector `(2/5, 3/10, 3/10, 0, …)` is a frequency vector with at most four alleles. -/
lemma two_fifths_freq (p : ℕ → ℝ)
    (hp : ∀ i, p i = if i = 0 then 2 / 5 else if i < 3 then 3 / 10 else 0) :
    (∀ i, 0 ≤ p i) ∧ Antitone p ∧ (∀ i, 4 ≤ i → p i = 0) ∧ ∑ᶠ i, p i = 1 ∧ p 0 = 2 / 5 := by
  have hvan3 : ∀ i, 3 ≤ i → p i = 0 := fun i hi => by
    rw [hp, ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨fun i => ?_, antitone_nat_of_succ_le fun n => ?_, fun i hi => hvan3 i (by omega),
    ?_, by rw [hp, ite_eq_left rfl]⟩
  · rw [hp]; split_ifs <;> norm_num
  · rw [hp, hp]; split_ifs <;> first | contradiction | omega | norm_num
  · rw [finsum_eq_sum_of_support_subset (s := Finset.range 3) p fun i hi => by
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra h
      exact hi (hvan3 i (not_lt.1 h))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hp]
    norm_num

/-- The frequency vector `(2/5, 3/10, 3/10, 0, …)`, with at most four alleles, is neither the
greedy vector `(2/5, 2/5, 1/5, 0, …)` nor the even vector `(2/5, 1/5, 1/5, 1/5, 0, …)`, so each
of its Rényi entropies lies strictly between the bounds
`1 / (1 - α) * log (2 * (2/5) ^ α + (1/5) ^ α)` and
`1 / (1 - α) * log ((2/5) ^ α + 3 * (1/5) ^ α)` (item 1). -/
example (p : ℕ → ℝ) (hp : ∀ i, p i = if i = 0 then 2 / 5 else if i < 3 then 3 / 10 else 0)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≠ 1) :
    1 / (1 - α) * Real.log (2 * (2 / 5) ^ α + (1 / 5) ^ α) <
        1 / (1 - α) * Real.log (∑ᶠ i, p i ^ α) ∧
      1 / (1 - α) * Real.log (∑ᶠ i, p i ^ α) <
        1 / (1 - α) * Real.log ((2 / 5) ^ α + 3 * (1 / 5) ^ α) := by
  obtain ⟨hnn, hanti, hvan, hsum, h0⟩ := two_fifths_freq p hp
  obtain ⟨hfl, hce⟩ := floor_ceil_two_fifths
  obtain ⟨hlo, hhi, hequ, heqt⟩ :=
    (renyi_entropy_bounds_of_most_frequent_allele.1 4 (by norm_num) p hnn hanti hvan hsum).2.2
      α hα0 hα1
  have eL : (⌊1 / p 0⌋ : ℝ) * p 0 ^ α + (1 - p 0 * ⌊1 / p 0⌋) ^ α =
      2 * (2 / 5) ^ α + (1 / 5) ^ α := by
    rw [h0, hfl]; norm_num
  have eU : p 0 ^ α + (((4 : ℕ) : ℝ) - 1) * ((1 - p 0) / (((4 : ℕ) : ℝ) - 1)) ^ α =
      (2 / 5) ^ α + 3 * (1 / 5) ^ α := by
    rw [h0]; norm_num
  rw [eL] at hlo heqt
  rw [eU] at hhi hequ
  refine ⟨lt_of_le_of_ne hlo fun h => ?_, lt_of_le_of_ne hhi fun h => ?_⟩
  · have h1 := heqt.1 h.symm 1
    rw [hp, h0, hce] at h1
    norm_num at h1
  · have h1 := hequ.1 h 1 le_rfl (by norm_num)
    rw [hp, h0] at h1
    norm_num at h1

/-- Every frequency vector with at most three alleles whose most frequent allele has frequency
`1/2` has Rényi entropy of order `2` between `log 2` and `log (8/3)`: the bounds of item 1 are
`-log (2 * (1/2) ^ 2)` and `-log ((1/2) ^ 2 + 2 * (1/4) ^ 2)`, and the order `2 > 1` reverses
the bounds `3/8 ≤ J ≤ 1/2` on the homozygosity. -/
example (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hanti : Antitone p) (hvan : ∀ i, 3 ≤ i → p i = 0)
    (hsum : ∑ᶠ i, p i = 1) (hM : p 0 = 1 / 2) :
    Real.log 2 ≤ -Real.log (∑ᶠ i, p i ^ (2 : ℝ)) ∧
      -Real.log (∑ᶠ i, p i ^ (2 : ℝ)) ≤ Real.log (8 / 3) := by
  obtain ⟨hlo, hhi, -, -⟩ :=
    (renyi_entropy_bounds_of_most_frequent_allele.1 3 (by norm_num) p hp hanti hvan hsum).2.2
      2 (by norm_num) (by norm_num)
  have hfl : ⌊1 / (1 / 2 : ℝ)⌋ = 2 := by norm_num
  rw [hM] at hlo hhi
  rw [hfl] at hlo
  have e1 : 1 / (1 - (2 : ℝ)) = -1 := by norm_num
  have eL : ((2 : ℤ) : ℝ) * (1 / 2 : ℝ) ^ (2 : ℝ) + (1 - 1 / 2 * ((2 : ℤ) : ℝ)) ^ (2 : ℝ) =
      1 / 2 := by
    rw [Real.rpow_two, Real.rpow_two]; norm_num
  have eU : (1 / 2 : ℝ) ^ (2 : ℝ) + (((3 : ℕ) : ℝ) - 1) *
      ((1 - 1 / 2) / (((3 : ℕ) : ℝ) - 1)) ^ (2 : ℝ) = 3 / 8 := by
    rw [Real.rpow_two, Real.rpow_two]; norm_num
  rw [e1, eL] at hlo
  rw [e1, eU] at hhi
  have h2 : Real.log 2 = -1 * Real.log (1 / 2) := by
    rw [one_div, Real.log_inv]; ring
  have h83 : Real.log (8 / 3) = -1 * Real.log (3 / 8) := by
    rw [show (3 / 8 : ℝ) = (8 / 3)⁻¹ by norm_num, Real.log_inv]; ring
  constructor
  · rw [h2]; linarith
  · rw [h83]; linarith

/-- For `M = 1/4` and four alleles, the greedy vector `t` has `⌊4⌋ = 4` entries `1/4`, and its
next entry `1 - 4 * (1/4)` is `0`, so it is a frequency vector with at most four alleles; its
Rényi entropy of every order is `log 4`, the entropy of the uniform vector (item 2). -/
example (t : ℕ → ℝ) (ht : ∀ i, t i = if (i : ℤ) < ⌊1 / (1 / 4 : ℝ)⌋ then (1 / 4 : ℝ)
      else if (i : ℤ) = ⌊1 / (1 / 4 : ℝ)⌋ then 1 - 1 / 4 * (⌊1 / (1 / 4 : ℝ)⌋ : ℝ) else 0)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≠ 1) :
    (∀ i, 4 ≤ i → t i = 0) ∧ 1 / (1 - α) * Real.log (∑ᶠ i, t i ^ α) = Real.log 4 := by
  obtain ⟨-, -, hvan, -, -, -, hval⟩ :=
    renyi_entropy_bounds_of_most_frequent_allele.2.1 4 (by norm_num) (1 / 4) (by norm_num)
      (by norm_num) t ht
  refine ⟨hvan, ?_⟩
  have hfl : ⌊1 / (1 / 4 : ℝ)⌋ = 4 := by norm_num
  rw [hval α hα0 hα1, hfl]
  have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα1)
  have e : ((4 : ℤ) : ℝ) * (1 / 4 : ℝ) ^ α + (1 - 1 / 4 * ((4 : ℤ) : ℝ)) ^ α =
      (4 : ℝ) ^ (1 - α) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, one_div, Real.inv_rpow (by norm_num)]
    norm_num [Real.zero_rpow hα0.ne']
    ring
  rw [e, Real.log_rpow (by norm_num)]
  field_simp

/-- For `M = 1/4` and four alleles, the even vector `u = (1/4, 1/4, 1/4, 1/4, 0, …)`, a frequency
vector by item 3, attains the upper bound of item 1, by its equality case on the right. -/
example (u : ℕ → ℝ) (hu : ∀ i, u i = if i = 0 then 1 / 4 else if i < 4 then (1 - 1 / 4) / (4 - 1)
    else 0) (α : ℝ) (hα0 : 0 < α) (hα1 : α ≠ 1) :
    1 / (1 - α) * Real.log (∑ᶠ i, u i ^ α) =
      1 / (1 - α) * Real.log (u 0 ^ α + (4 - 1) * ((1 - u 0) / (4 - 1)) ^ α) := by
  obtain ⟨hnn, hanti, hvan, hsum, -, -⟩ :=
    renyi_entropy_bounds_of_most_frequent_allele.2.2.1 4 (by norm_num) (1 / 4) (by norm_num)
      (by norm_num) u (by exact_mod_cast hu)
  have h := ((renyi_entropy_bounds_of_most_frequent_allele.1 4 (by norm_num) u hnn hanti hvan
    hsum).2.2 α hα0 hα1).2.2.1
  have h0 : u 0 = 1 / 4 := by rw [hu, ite_eq_left rfl]
  exact_mod_cast h.2 fun i hi1 hi4 => by
    rw [hu, ite_eq_right (by omega), ite_eq_left hi4, h0]
    norm_num

/-- With no bound on the number of alleles, the Rényi entropy of order `1/2` exceeds `10` at some
frequency vector whose most frequent allele has frequency `1/2` (item 4). -/
example : ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i) ∧ Antitone p ∧ (Function.support p).Finite ∧
    ∑ᶠ i, p i = 1 ∧ p 0 = 1 / 2 ∧
      10 < 1 / (1 - 1 / 2) * Real.log (∑ᶠ i, p i ^ (1 / 2 : ℝ)) :=
  renyi_entropy_bounds_of_most_frequent_allele.2.2.2.1 (1 / 2) (by norm_num) (by norm_num) (1 / 2)
    (by norm_num) (by norm_num) 10

/-- The frequency vector `(1/2, 1/2, 0, …)` has Rényi entropy `log 2` of order `2`, below the
bound `2 * log 2` of item 5. -/
example (p : ℕ → ℝ) (hp : ∀ i, p i = if i < 2 then 1 / 2 else 0) :
    1 / (1 - 2) * Real.log (∑ᶠ i, p i ^ (2 : ℝ)) = Real.log 2 ∧
      1 / (1 - 2) * Real.log (∑ᶠ i, p i ^ (2 : ℝ)) ≤ 2 / (2 - 1) * Real.log (1 / p 0) := by
  have hvan : ∀ i, 2 ≤ i → p i = 0 := fun i hi => by rw [hp, ite_eq_right (by omega)]
  have hsupp : ∀ g : ℝ → ℝ, g 0 = 0 → ∑ᶠ i, g (p i) = g (p 0) + g (p 1) := fun g hg => by
    rw [finsum_eq_sum_of_support_subset (s := Finset.range 2) (fun i => g (p i)) fun i hi => by
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra h
      exact hi (by simp only [hvan i (not_lt.1 h), hg])]
    simp [Finset.sum_range_succ]
  have hnn : ∀ i, 0 ≤ p i := fun i => by rw [hp]; split_ifs <;> norm_num
  have hanti : Antitone p := antitone_nat_of_succ_le fun n => by
    rw [hp, hp]; split_ifs <;> first | omega | norm_num
  have hfin : (Function.support p).Finite :=
    (Set.finite_Iio 2).subset fun i hi => by
      by_contra h
      exact hi (hvan i (not_lt.1 h))
  have h0 : p 0 = 1 / 2 := by rw [hp, ite_eq_left (by norm_num)]
  have h1 : p 1 = 1 / 2 := by rw [hp, ite_eq_left (by norm_num)]
  have hsum : ∑ᶠ i, p i = 1 := by
    have h := hsupp id rfl
    simp only [id] at h
    rw [h, h0, h1]; norm_num
  have hJ : ∑ᶠ i, p i ^ (2 : ℝ) = 1 / 2 := by
    rw [hsupp (fun x : ℝ => x ^ (2 : ℝ)) (by norm_num), h0, h1, Real.rpow_two]; norm_num
  refine ⟨?_, renyi_entropy_bounds_of_most_frequent_allele.2.2.2.2 2 (by norm_num) p hnn hanti
    hfin hsum⟩
  rw [hJ, one_div (2 : ℝ), Real.log_inv]
  norm_num

end DomainsTest.Biology.PopulationGenetics.RenyiEntropyMajorization
