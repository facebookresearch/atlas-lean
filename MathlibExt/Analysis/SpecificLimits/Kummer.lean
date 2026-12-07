/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Kummer's test for series of positive terms

These proofs are adapted from a prior formalization of Vyacheslav M. Abramov's
*Extension of the Bertrand–De Morgan test and its application*
([arXiv:1901.05843v7](https://arxiv.org/abs/1901.05843v7)), in
`FormalizedPapers.Analysis.Abramov2019.BertrandDeMorgan.ExtendedTest`.
-/

public section

open Filter Finset
open scoped BigOperators

/-- Kummer's convergence test. For positive terms `a` and eventually positive weights `z`,
a uniform positive lower bound on `z n * (a n / a (n + 1)) - z (n + 1)` for large `n`
implies that `a` is summable. -/
theorem summable_of_kummer (a z : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hz : ∀ᶠ n in atTop, 0 < z n)
    (h : ∃ d > 0, ∀ᶠ n in atTop, d ≤ z n * (a n / a (n + 1)) - z (n + 1)) :
    Summable a := by
  obtain ⟨d, hd, hineq⟩ := h
  rw [Filter.eventually_atTop] at hz hineq
  obtain ⟨N₁, hN₁⟩ := hz
  obtain ⟨N₂, hN₂⟩ := hineq
  let N := max N₁ N₂
  have hbound : ∀ m : ℕ, ∑ n ∈ Finset.Ico N m, a (n + 1) ≤ z N * a N / d := by
    intro m
    by_cases hm : N ≤ m
    · have hterm : ∀ n ∈ Finset.Ico N m,
          d * a (n + 1) ≤ z n * a n - z (n + 1) * a (n + 1) := by
        intro n hn
        have hn2 : N₂ ≤ n := (le_max_right _ _).trans (mem_Ico.1 hn).1
        have hi := hN₂ n hn2
        have han : a (n + 1) ≠ 0 := ne_of_gt (ha (n + 1))
        calc
          d * a (n + 1) ≤
              (z n * (a n / a (n + 1)) - z (n + 1)) * a (n + 1) :=
            mul_le_mul_of_nonneg_right hi (le_of_lt (ha (n + 1)))
          _ = z n * a n - z (n + 1) * a (n + 1) := by field_simp [han]
      have hsum := sum_le_sum (fun n hn => hterm n hn)
      rw [← mul_sum] at hsum
      have htel : ∑ n ∈ Finset.Ico N m,
          (z n * a n - z (n + 1) * a (n + 1)) = z N * a N - z m * a m := by
        simpa only [neg_sub_neg] using
          (sum_Ico_sub (fun n ↦ -(z n * a n)) hm)
      rw [htel] at hsum
      have hz_m : 0 < z m := hN₁ m ((le_max_left _ _).trans hm)
      have hnonneg : 0 ≤ z m * a m := mul_nonneg (le_of_lt hz_m) (le_of_lt (ha m))
      have hd0 : 0 < d := hd
      apply (le_div_iff₀ hd0).2
      nlinarith
    · have hempty : Finset.Ico N m = ∅ := by ext x; simp; omega
      rw [hempty, sum_empty]
      have hzN : 0 < z N := hN₁ N (le_max_left _ _)
      exact div_nonneg (mul_nonneg (le_of_lt hzN) (le_of_lt (ha N))) (le_of_lt hd)
  apply (summable_nat_add_iff (N + 1)).1
  refine summable_of_sum_range_le (c := z N * a N / d) (fun n ↦ le_of_lt (ha (n + (N + 1)))) fun m ↦ ?_
  calc
    ∑ n ∈ Finset.range m, a (n + (N + 1)) = ∑ n ∈ Finset.Ico N (N + m), a (n + 1) := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      apply sum_congr rfl
      intro n _
      congr 1
      omega
    _ ≤ z N * a N / d := hbound (N + m)

/-- Kummer's divergence test with a uniform negative bound. Suppose `a` has positive terms,
the weights `z` are eventually positive, and the partial sums of `1 / z j` over `1 ≤ j ≤ n` tend
to infinity. If `z n * (a n / a (n + 1)) - z (n + 1) ≤ -d` eventually for some `d > 0`,
then `a` is not summable. -/
theorem not_summable_of_kummer_of_uniform_negative_bound (a z : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (hz : ∀ᶠ n in atTop, 0 < z n)
    (hzdiv : Tendsto (fun n => ∑ j ∈ Finset.Icc 1 n, 1 / z j) atTop atTop)
    (h : ∃ d > 0, ∀ᶠ n in atTop, z n * (a n / a (n + 1)) - z (n + 1) ≤ -d) :
    ¬ Summable a := by
  intro hsum
  obtain ⟨d, hd, hineq⟩ := h
  rw [Filter.eventually_atTop] at hz hineq
  obtain ⟨N₁, hN₁⟩ := hz
  obtain ⟨N₂, hN₂⟩ := hineq
  let N := max N₁ N₂
  have hmono : ∀ n : ℕ, N ≤ n → z n * a n < z (n + 1) * a (n + 1) := by
    intro n hn
    have hi := hN₂ n ((le_max_right _ _).trans hn)
    have hasn := ha (n + 1)
    have hmul := mul_le_mul_of_nonneg_right hi (le_of_lt hasn)
    have hane : a (n + 1) ≠ 0 := ne_of_gt hasn
    have hzrel : z n * a n - z (n + 1) * a (n + 1) ≤ -d * a (n + 1) := by
      calc
        z n * a n - z (n + 1) * a (n + 1) =
            (z n * (a n / a (n + 1)) - z (n + 1)) * a (n + 1) := by
          field_simp [hane]
        _ ≤ _ := hmul
    nlinarith
  have hprod : ∀ n : ℕ, N ≤ n → z N * a N ≤ z n * a n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (le_of_lt (hmono n hn))
  have hmajor : ∀ n : ℕ, N ≤ n → 1 / z n ≤ a n / (z N * a N) := by
    intro n hn
    have hzn : 0 < z n := hN₁ n ((le_max_left _ _).trans hn)
    have hzN : 0 < z N := hN₁ N (le_max_left _ _)
    have han : 0 < a n := ha n
    have haN : 0 < a N := ha N
    have hp := hprod n hn
    apply (div_le_div_iff₀ hzn (mul_pos hzN haN)).2
    nlinarith
  have hscaled : Summable (fun n => a n / (z N * a N)) := hsum.div_const _
  have htail : Summable (fun n => 1 / z (n + N)) := by
    apply Summable.of_nonneg_of_le (f := fun n => a (n + N) / (z N * a N))
      (fun n => one_div_nonneg.mpr (le_of_lt (hN₁ _ (by omega))))
      (fun n => hmajor _ (by omega))
    exact (summable_nat_add_iff N).2 hscaled
  have hrecip : Summable (fun n => 1 / z n) := (summable_nat_add_iff N).1 htail
  have hpartial : Tendsto (fun n => ∑ j ∈ Finset.Icc 1 n, 1 / z j)
      atTop (nhds (∑' j : ℕ, 1 / z j - 1 / z 0)) := by
    have hsumrange := hrecip.hasSum.tendsto_sum_nat
    have hshift := hsumrange.comp (tendsto_add_atTop_nat 1)
    convert hshift.sub_const (1 / z 0) using 1
    · funext n
      change ∑ j ∈ Finset.Icc 1 n, 1 / z j =
        (∑ j ∈ Finset.range (n + 1), 1 / z j) - 1 / z 0
      rw [show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by
        ext j; simp; omega]
      simp
  exact not_tendsto_atTop_of_tendsto_nhds hpartial hzdiv
