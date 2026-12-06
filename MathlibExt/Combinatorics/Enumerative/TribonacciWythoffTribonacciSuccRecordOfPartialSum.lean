/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Nth
public import MathlibExt.Combinatorics.Enumerative.TrithoffRowDifference
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber


/-!
# Partial sums along Tribonacci successor record indices

For a real root of the Tribonacci cubic and any choice of canonical representations, for
every k ≥ 2, the sums T_{P(2)} + ⋯ + T_{P(k)} and T_{Q(2)} + ⋯ + T_{Q(k)} over the positive
and negative error indices, starting at the second index and excluding P(1) = 1 and
Q(1) = 2, are strict positive and negative successor records, respectively.
A second-order error relation controls the signs and gives infinite
index sets. A bound for binary words without three consecutive ones confines every smaller
representation to the same weights, where termwise comparison proves strictness.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 4, part 2 and its negative analogue (`jis-2025-25.5.4-prop-4`).
-/

namespace MetaMathlibExt

private def error (α : ℝ) (i : ℕ) : ℝ :=
  (tribonacci (i + 1) : ℝ) - α * tribonacci i

private theorem root_bounds (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) :
    1 < α ∧ α < 2 := by
  have hp : 0 < α := by
    by_contra! h
    have hc := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg α) h
    nlinarith [sq_nonneg (α + 1 / 2)]
  have h1 : 1 < α := by
    by_contra! h
    have hc := mul_nonneg hp.le (sub_nonneg.mpr h)
    nlinarith [mul_nonneg (sq_nonneg α) (sub_nonneg.mpr h)]
  constructor
  · exact h1
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg α),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]

private theorem error_rec (α : ℝ) (i : ℕ) :
    error α (i + 3) = error α (i + 2) + error α (i + 1) + error α i := by
  unfold error
  rw [tribonacci.eq_4 (i + 1), tribonacci.eq_4 i]
  push_cast
  ring

private theorem error_relation (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) (i : ℕ) :
    error α i + (α ^ 2 - α) * error α (i + 1) + α * error α (i + 2) = 0 := by
  induction i with
  | zero => simp [error, tribonacci]; ring
  | succ i ih =>
    have hr := error_rec α i
    have hnext : error α (i + 1) + (α ^ 2 - α) * error α (i + 2) +
        α * error α (i + 3) =
        α * (error α i + (α ^ 2 - α) * error α (i + 1) +
          α * error α (i + 2)) := by
      linear_combination α * hr - error α (i + 1) * hα
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, ih, mul_zero] using hnext

private theorem error_pair_ne (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) (i : ℕ) :
    ¬ (error α i = 0 ∧ error α (i + 1) = 0) := by
  induction i with
  | zero => simp [error, tribonacci]
  | succ i ih =>
    rintro ⟨h₁, h₂⟩
    have hr := error_relation α hα i
    have hz : error α i = 0 := by
      simp only [Nat.add_assoc] at h₂
      simpa only [h₁, h₂, mul_zero, add_zero] using hr
    exact ih ⟨hz, h₁⟩

private theorem error_signs (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) (i : ℕ) :
    (0 < error α i ∨ 0 < error α (i + 1) ∨ 0 < error α (i + 2)) ∧
    (error α i < 0 ∨ error α (i + 1) < 0 ∨ error α (i + 2) < 0) := by
  have ha := (root_bounds α hα).1
  have hc : 0 < α ^ 2 - α := by nlinarith
  have hr := error_relation α hα i
  have hn := error_pair_ne α hα i
  constructor
  · by_contra! h
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hc.le h.2.1
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ α) h.2.2
    have hz : error α i = 0 := by linarith
    have hz₁ : error α (i + 1) = 0 := by nlinarith
    exact hn ⟨hz, hz₁⟩
  · by_contra! h
    have h₁ := mul_nonneg hc.le h.2.1
    have h₂ := mul_nonneg (by linarith : 0 ≤ α) h.2.2
    have hz : error α i = 0 := by linarith
    have hz₁ : error α (i + 1) = 0 := by nlinarith
    exact hn ⟨hz, hz₁⟩

private theorem positive_indices_infinite (α : ℝ)
    (hα : α ^ 3 = α ^ 2 + α + 1) :
    (Set.ofPred fun i => 0 < error α i).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro i
  rcases (error_signs α hα (i + 1)).1 with h | h | h
  · exact ⟨i + 1, h, by omega⟩
  · exact ⟨i + 1 + 1, h, by omega⟩
  · exact ⟨i + 1 + 2, h, by omega⟩

private theorem negative_indices_infinite (α : ℝ)
    (hα : α ^ 3 = α ^ 2 + α + 1) :
    (Set.ofPred fun i => error α i < 0).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro i
  rcases (error_signs α hα (i + 1)).2 with h | h | h
  · exact ⟨i + 1, h, by omega⟩
  · exact ⟨i + 1 + 1, h, by omega⟩
  · exact ⟨i + 1 + 2, h, by omega⟩

private theorem trib_step (i : ℕ) : tribonacci i ≤ tribonacci (i + 1) := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | i + 3 =>
    rw [tribonacci.eq_4 (i + 1), tribonacci.eq_4 i]
    omega

private theorem trib_mono : Monotone tribonacci :=
  monotone_nat_of_le_succ trib_step

private theorem sparse_sum_bound (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ i, ¬ (p i ∧ p (i + 1) ∧ p (i + 2))) (k : ℕ) :
    (∑ i ∈ Finset.range k, if p i then tribonacci (i + 3) else 0) <
      tribonacci (k + 3) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [tribonacci]
    | 1 => simp only [Finset.sum_range_one]; split <;> decide
    | 2 =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
      split <;> split <;> decide
    | k + 3 =>
      have h₀ := ih k (by omega)
      have h₁ := ih (k + 1) (by omega)
      have h₂ := ih (k + 2) (by omega)
      have hrec : tribonacci (k + 3 + 3) =
          tribonacci (k + 2 + 3) + tribonacci (k + 1 + 3) + tribonacci (k + 3) :=
        tribonacci.eq_4 (k + 3)
      rw [Finset.sum_range_succ]
      by_cases hlast : p (k + 2)
      · rw [ite_eq_left hlast, Finset.sum_range_succ]
        by_cases hprev : p (k + 1)
        · rw [ite_eq_left hprev, Finset.sum_range_succ]
          have hzero : ¬ p k := fun h => hp k ⟨h, hprev, hlast⟩
          rw [ite_eq_right hzero]
          omega
        · rw [ite_eq_right hprev]
          omega
      · rw [ite_eq_right hlast]
        omega

private theorem enumeration_sum (p : ℕ → Prop) [DecidablePred p]
    (hp : (Set.ofPred p).Infinite) (a : ℕ) (ha : a < 3)
    (hfirst : ∀ i < 3, p i ↔ i = a) (j : ℕ) (hj : 1 ≤ j) :
    (∑ s ∈ Finset.range j, tribonacci (Nat.nth p (s + 1))) =
      ∑ i ∈ Finset.range (Nat.nth p j - 2),
        if p (i + 3) then tribonacci (i + 3) else 0 := by
  have hzero : Nat.nth p 0 = a := by
    have hle : Nat.nth p 0 ≤ a :=
      (Nat.isLeast_nth_of_infinite hp 0).2 ⟨(hfirst a ha).2 rfl, by simp⟩
    exact (hfirst _ (by omega)).1 (Nat.nth_mem_of_infinite hp 0)
  have hge : 3 ≤ Nat.nth p 1 := by
    by_contra! h
    have he := (hfirst _ h).1 (Nat.nth_mem_of_infinite hp 1)
    have hlt := Nat.nth_strictMono hp (show 0 < 1 by decide)
    omega
  have hbound : 3 ≤ Nat.nth p j := le_trans hge (Nat.nth_monotone hp hj)
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun s _ => Nat.nth p (s + 1) - 3)
  · intro s hs
    have hs' : s + 1 ≤ j := by simpa using Finset.mem_range.mp hs
    have hlo := le_trans hge (Nat.nth_monotone hp (by omega : 1 ≤ s + 1))
    have hhi := Nat.nth_monotone hp hs'
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · omega
    · simpa only [Nat.sub_add_cancel hlo] using Nat.nth_mem_of_infinite hp (s + 1)
  · intro s hs t ht he
    have hslo := le_trans hge (Nat.nth_monotone hp (by omega : 1 ≤ s + 1))
    have htlo := le_trans hge (Nat.nth_monotone hp (by omega : 1 ≤ t + 1))
    have he' : Nat.nth p (s + 1) = Nat.nth p (t + 1) := by omega
    have hh := Nat.nth_injective hp he'
    omega
  · intro i hi
    obtain ⟨hi, hpi⟩ := Finset.mem_filter.mp hi
    obtain ⟨t, ht⟩ := Nat.subset_range_nth hpi
    have htle : t ≤ j := by
      apply (Nat.nth_le_nth hp).1
      rw [ht]
      have hh := Finset.mem_range.mp hi
      omega
    have htpos : 0 < t := by
      by_contra! h
      have hz : t = 0 := by omega
      rw [hz, hzero] at ht
      omega
    refine ⟨t - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show t - 1 + 1 = t by omega, ht]
    omega
  · intro s hs
    have hlo := le_trans hge (Nat.nth_monotone hp (by omega : 1 ≤ s + 1))
    congr 1
    omega

private theorem word_sum (w : List ℕ) (k : ℕ) (f : ℕ → ℕ)
    (hz : ∀ i, k ≤ i → w.getD i 0 = 0) :
    (∑ i ∈ Finset.range w.length, w.getD i 0 * f i) =
      ∑ i ∈ Finset.range k, w.getD i 0 * f i := by
  by_cases h : k ≤ w.length
  · have he : w.length = k + (w.length - k) := by omega
    rw [he, Finset.sum_range_add]
    have ht : (∑ i ∈ Finset.range (w.length - k), w.getD (k + i) 0 * f (k + i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hz _ (by omega), zero_mul]
    rw [ht, add_zero]
  · have he : k = w.length + (k - w.length) := by omega
    rw [he, Finset.sum_range_add]
    have ht : (∑ i ∈ Finset.range (k - w.length),
        w.getD (w.length + i) 0 * f (w.length + i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [List.getD_eq_default _ _ (by omega), zero_mul]
    rw [ht, add_zero]

private theorem successor_error_sum (α σ : ℝ) (w : List ℕ) (k : ℕ)
    (hz : ∀ i, k ≤ i → w.getD i 0 = 0) :
    σ * ((tribonacciValue (0 :: w) : ℝ) - α * tribonacciValue w) =
      ∑ i ∈ Finset.range k, (w.getD i 0 : ℝ) * (σ * error α (i + 3)) := by
  have hs : tribonacciValue (0 :: w) =
      ∑ i ∈ Finset.range w.length, w.getD i 0 * tribonacci (i + 4) := by
    simp [tribonacciValue, Finset.sum_range_succ', Nat.add_assoc]
  rw [hs, word_sum w k _ hz]
  unfold tribonacciValue
  rw [word_sum w k _ hz]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [error, Nat.add_assoc]
  ring

private theorem digit_bound (w : List ℕ) (hw : ∀ d ∈ w, d ≤ 1) (i : ℕ) :
    w.getD i 0 ≤ 1 := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hw _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

private theorem digit_weight_le (w : List ℕ) (i : ℕ) (hi : w.getD i 0 ≠ 0) :
    tribonacci (i + 3) ≤ tribonacciValue w := by
  have hil : i < w.length := by
    by_contra! h
    exact hi (List.getD_eq_default _ _ h)
  have hle := Finset.single_le_sum (fun j (_ : j ∈ Finset.range w.length) =>
    Nat.zero_le (w.getD j 0 * tribonacci (j + 3))) (Finset.mem_range.mpr hil)
  have hmul := Nat.mul_le_mul_right (tribonacci (i + 3)) (show 1 ≤ w.getD i 0 by omega)
  have hmul' : tribonacci (i + 3) ≤ w.getD i 0 * tribonacci (i + 3) := by
    simpa only [one_mul] using hmul
  exact hmul'.trans hle

private theorem record_of_sign (α σ : ℝ) (R : ℕ → List ℕ)
    (hR : ∀ n, IsTribonacciRepr (R n) n) (j : ℕ) (hj : 1 ≤ j)
    (hp : (Set.ofPred fun i => 0 < σ * error α i).Infinite)
    (ha : ∃ a < 3, ∀ i < 3, (0 < σ * error α i) ↔ i = a)
    (htriple : ∀ i, ¬ (0 < σ * error α i ∧ 0 < σ * error α (i + 1) ∧
      0 < σ * error α (i + 2))) :
    let n := ∑ s ∈ Finset.range j,
      tribonacci (Nat.nth (fun i => 0 < σ * error α i) (s + 1))
    0 < n ∧ ∀ m < n,
      σ * ((tribonacciValue (0 :: R m) : ℝ) - α * m) <
        σ * ((tribonacciValue (0 :: R n) : ℝ) - α * n) := by
  classical
  let p (i : ℕ) := 0 < σ * error α i
  let k := Nat.nth p j - 2
  let w := (List.range k).map fun i => if p (i + 3) then 1 else 0
  let n := ∑ s ∈ Finset.range j, tribonacci (Nat.nth p (s + 1))
  change 0 < n ∧ ∀ m < n, _
  obtain ⟨a, ha, hfirst⟩ := ha
  change (Set.ofPred p).Infinite at hp
  change ∀ i < 3, p i ↔ i = a at hfirst
  have hvalue (q : ℕ) : tribonacciValue (R q) = q := (hR q).2.2
  have hn : n = ∑ i ∈ Finset.range k, if p (i + 3) then tribonacci (i + 3) else 0 :=
    enumeration_sum p hp a ha hfirst j hj
  have hd (i : ℕ) (hi : i < k) : w.getD i 0 = if p (i + 3) then 1 else 0 := by
    dsimp only [w]
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have hw : ∀ d ∈ w, d ≤ 1 := by
    intro d h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    split <;> omega
  have hz : ∀ i, k ≤ i → w.getD i 0 = 0 := by
    intro i hi
    apply List.getD_eq_default
    simpa [w] using hi
  have hv : tribonacciValue w = n := by
    unfold tribonacciValue
    simp only [w, List.length_map, List.length_range]
    rw [hn]
    apply Finset.sum_congr rfl
    intro i hi
    change w.getD i 0 * tribonacci (i + 3) = _
    rw [hd i (Finset.mem_range.mp hi)]
    split <;> simp
  have hb : n < tribonacci (k + 3) := by
    rw [hn]
    exact sparse_sum_bound (fun i => p (i + 3))
      (fun i => by simpa only [Nat.add_assoc] using htriple (i + 3)) k
  have hpos : 0 < n := by
    have hf : Nat.nth p 0 < 3 := by
      have hh := (Nat.isLeast_nth_of_infinite hp 0).2
        ⟨(hfirst a ha).2 rfl, by simp⟩
      omega
    have hneq := Nat.nth_strictMono hp (show 0 < 1 by decide)
    have hge : 3 ≤ Nat.nth p 1 := by
      by_contra! h
      have h₀ := (hfirst _ hf).1 (Nat.nth_mem_of_infinite hp 0)
      have h₁ := (hfirst _ h).1 (Nat.nth_mem_of_infinite hp 1)
      omega
    have ht : 1 ≤ tribonacci (Nat.nth p 1) :=
      trib_mono hge
    have hs := Finset.single_le_sum (fun s (_ : s ∈ Finset.range j) =>
      Nat.zero_le (tribonacci (Nat.nth p (s + 1))))
      (Finset.mem_range.mpr (show 0 < j by omega))
    change tribonacci (Nat.nth p 1) ≤ n at hs
    omega
  refine ⟨hpos, ?_⟩
  intro m hm
  have hmz : ∀ i, k ≤ i → (R m).getD i 0 = 0 := by
    intro i hi
    by_contra h
    have ht := digit_weight_le (R m) i h
    have hh := trib_mono (show k + 3 ≤ i + 3 by omega)
    rw [hvalue m] at ht
    omega
  have hmval : (∑ i ∈ Finset.range k, (R m).getD i 0 * tribonacci (i + 3)) = m :=
    (word_sum (R m) k _ hmz).symm.trans (hR m).2.2
  have hlt : (∑ i ∈ Finset.range k, (R m).getD i 0 * tribonacci (i + 3)) <
      ∑ i ∈ Finset.range k, w.getD i 0 * tribonacci (i + 3) := by
    rw [hmval, ← word_sum w k _ hz]
    change m < tribonacciValue w
    rw [hv]
    exact hm
  obtain ⟨i, hi, hdi⟩ := Finset.exists_lt_of_sum_lt hlt
  rw [hd i (Finset.mem_range.mp hi)] at hdi
  have hpi : p (i + 3) := by
    by_contra h
    simp only [ite_eq_right h, zero_mul] at hdi
    omega
  rw [ite_eq_left hpi, one_mul] at hdi
  have hmi : (R m).getD i 0 = 0 := by
    by_contra h
    have he : (R m).getD i 0 = 1 := by
      have hh := digit_bound (R m) (hR m).1 i
      omega
    rw [he, one_mul] at hdi
    exact (lt_irrefl _ hdi)
  have hs : (∑ i ∈ Finset.range k, ((R m).getD i 0 : ℝ) * (σ * error α (i + 3))) <
      ∑ i ∈ Finset.range k, (w.getD i 0 : ℝ) * (σ * error α (i + 3)) := by
    apply Finset.sum_lt_sum
    · intro t ht
      rw [hd t (Finset.mem_range.mp ht)]
      by_cases hp' : p (t + 3)
      · rw [ite_eq_left hp']
        simp only [Nat.cast_one, one_mul]
        exact mul_le_of_le_one_left (le_of_lt hp')
          (by exact_mod_cast digit_bound (R m) (hR m).1 t)
      · rw [ite_eq_right hp']
        simp only [Nat.cast_zero, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hp')
    · refine ⟨i, hi, ?_⟩
      rw [hmi, hd i (Finset.mem_range.mp hi), ite_eq_left hpi]
      simpa using hpi
  have hs' := tribonacciValue_cons_zero_of_noncanonical w (R n) n hw hv (hR n)
  rw [← successor_error_sum α σ (R m) k hmz,
    ← successor_error_sum α σ w k hz, hs', hv, hvalue m] at hs
  exact hs

/-- **Partial sums along the positive and negative indices are records.** Let $T_n$ be the
Tribonacci numbers ($T_0 = T_1 = 0$, $T_2 = 1$, $T_{n+3} = T_{n+2} + T_{n+1} + T_n$) and let
$\alpha$ be a real number with $\alpha^3 = \alpha^2 + \alpha + 1$. For each $n$ fix a Tribonacci
representation $R(n) = (r_0, r_1, \dots, r_{\ell-1})$ of $n$: digits in $\{0, 1\}$ with no three
consecutive ones and $n = \sum_i r_i T_{i+3}$. Let $\mathrm{out}(n) = \sum_i r_i T_{i+4}$ be the
Tribonacci successor of $n$. Call $n$ a positive record if $n > 0$ and
$\mathrm{out}(m) - \alpha m < \mathrm{out}(n) - \alpha n$ for every $m < n$, and a negative
record if $n > 0$ and $\mathrm{out}(n) - \alpha n < \mathrm{out}(m) - \alpha m$ for every
$m < n$. Let $P(1) < P(2) < \cdots$ list the indices $i$ with $T_{i+1} - \alpha T_i > 0$, and
$Q(1) < Q(2) < \cdots$ those with $T_{i+1} - \alpha T_i < 0$. Then for every $k \ge 2$ the
number $T_{P(2)} + \cdots + T_{P(k)}$ is a positive record and $T_{Q(2)} + \cdots + T_{Q(k)}$ is
a negative record.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 4, part 2 and its negative analogue (`jis-2025-25.5.4-prop-4`). -/
public theorem tribonacciSucc_record_of_partial_sum (α : ℝ)
    (hα : α ^ 3 = α ^ 2 + α + 1) (R : ℕ → List ℕ) (hR : ∀ n, IsTribonacciRepr (R n) n)
    (j : ℕ) (hj : 1 ≤ j) :
    (let n := (∑ s ∈ Finset.range j,
        tribonacci (Nat.nth (fun i => 0 < (tribonacci (i + 1) : ℝ) - α * tribonacci i) (s + 1)));
      0 < n ∧ ∀ m < n, (tribonacciValue (0 :: R m) : ℝ) - α * m <
        tribonacciValue (0 :: R n) - α * n) ∧
    (let n := (∑ s ∈ Finset.range j,
        tribonacci (Nat.nth (fun i => (tribonacci (i + 1) : ℝ) - α * tribonacci i < 0) (s + 1)));
      0 < n ∧ ∀ m < n, (tribonacciValue (0 :: R n) : ℝ) - α * n <
        tribonacciValue (0 :: R m) - α * m)
    := by
  have hb := (root_bounds α hα).1
  have hlowp : ∀ i < 3, 0 < error α i ↔ i = 1 := by
    intro i hi
    interval_cases i <;> simp [error, tribonacci]
    linarith
  have hlown : ∀ i < 3, error α i < 0 ↔ i = 2 := by
    intro i hi
    interval_cases i <;> simp [error, tribonacci]
    linarith
  have hpos := record_of_sign α 1 R hR j hj
    (by simpa only [one_mul] using positive_indices_infinite α hα)
    ⟨1, by decide, by simpa only [one_mul] using hlowp⟩ (by
      intro i h
      simp only [one_mul] at h
      rcases (error_signs α hα i).2 with hn | hn | hn <;> linarith)
  have hneg := record_of_sign α (-1) R hR j hj
    (by simpa only [neg_one_mul, neg_pos] using negative_indices_infinite α hα)
    ⟨2, by decide, by simpa only [neg_one_mul, neg_pos] using hlown⟩ (by
      intro i h
      simp only [neg_one_mul, neg_pos] at h
      rcases (error_signs α hα i).1 with hp | hp | hp <;> linarith)
  constructor
  · simpa only [one_mul, error] using hpos
  · simpa only [neg_one_mul, neg_pos, neg_lt_neg_iff, error] using hneg

end MetaMathlibExt
