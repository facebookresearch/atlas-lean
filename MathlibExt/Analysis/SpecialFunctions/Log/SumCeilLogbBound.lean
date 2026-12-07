/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.NormNum.NatLog

/-!
# A bound on sums of ceilings of binary logarithms

For `n ≥ 2`, `∑_{k=1}^{n} ⌈log₂ k⌉ < n log₂ n` (the sum is written as `∑_{i<n} ⌈log₂ (n - i)⌉`). This is
the classical worst-case comparison count of binary insertion sort compared with `n log₂ n`.

## Main declarations

* `Real.sum_range_ceil_logb_two_lt`
-/

@[expose] public section

open scoped BigOperators

namespace Real

/-- For `n ≥ 2`, `∑_{i < n} ⌈log₂ (n - i)⌉ < n log₂ n`. -/
theorem sum_range_ceil_logb_two_lt (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * Real.logb 2 n >
      ((∑ i ∈ Finset.range n, ⌈Real.logb 2 ((n - i : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) := by
  have hreverse :
      (∑ i ∈ Finset.range n, Nat.clog 2 (n - i)) =
        ∑ k ∈ Finset.range n, Nat.clog 2 (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => Nat.clog 2 (k + 1)) n]
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    have hi' := Finset.mem_range.mp hi
    omega
  have hformula (m : ℕ) (hm : 1 ≤ m) :
      ((∑ k ∈ Finset.range m, Nat.clog 2 (k + 1) : ℕ) : ℤ) =
        (m : ℤ) * (Nat.clog 2 m : ℤ) - (2 : ℤ) ^ Nat.clog 2 m + 1 := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        by_cases hp : 2 ^ Nat.clog 2 m = m
        · have hlt : Nat.clog 2 (m + 1) > Nat.clog 2 m :=
            (Nat.clog_lt_clog_succ_iff Nat.one_lt_two).2 hp
          have hpow : m + 1 ≤ 2 ^ (Nat.clog 2 m + 1) := by
            rw [pow_succ, hp]
            omega
          have hle : Nat.clog 2 (m + 1) ≤ Nat.clog 2 m + 1 :=
            (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 hpow
          have hc : Nat.clog 2 (m + 1) = Nat.clog 2 m + 1 := by omega
          rw [Finset.sum_range_succ, Nat.cast_add, ih, hc]
          norm_num only [Nat.cast_add, Nat.cast_one, pow_succ]
          have hpz : (2 : ℤ) ^ Nat.clog 2 m = (m : ℤ) := by exact_mod_cast hp
          rw [hpz]
          ring
        · have hc : Nat.clog 2 (m + 1) = Nat.clog 2 m :=
            (Nat.clog_eq_clog_succ_iff Nat.one_lt_two).2 hp |>.symm
          rw [Finset.sum_range_succ, Nat.cast_add, ih, hc]
          norm_num only [Nat.cast_add, Nat.cast_one]
          ring
  have hfz := hformula n (by omega)
  have hfr :
      ((∑ k ∈ Finset.range n, Nat.clog 2 (k + 1) : ℕ) : ℝ) =
        (n : ℝ) * (Nat.clog 2 n : ℝ) - (2 : ℝ) ^ Nat.clog 2 n + 1 := by
    exact_mod_cast hfz
  have hceil_cast : ∀ i : ℕ,
      ⌈Real.logb 2 ((n - i : ℕ) : ℝ)⌉₊ = Nat.clog 2 (n - i) :=
    fun i => Real.natCeil_logb_natCast 2 (n - i)
  simp_rw [hceil_cast]
  rw [hreverse, hfr]
  have hlog0 : 0 ≤ Real.logb (2 : ℝ) n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have hceil : Real.logb (2 : ℝ) n + 1 > (Nat.clog 2 n : ℝ) := by
    rw [← Real.natCeil_logb_natCast]
    exact Nat.ceil_lt_add_one hlog0
  by_cases hp : 2 ^ Nat.clog 2 n = n
  · have hlog : Real.logb (2 : ℝ) n = Nat.clog 2 n := by
      rw [← hp]
      push_cast
      rw [Real.logb_pow]
      norm_num [Real.logb]
    rw [hlog]
    have hpowR : (2 : ℝ) ^ Nat.clog 2 n = n := by exact_mod_cast hp
    rw [hpowR]
    have hnR : (n : ℝ) > 1 := by exact_mod_cast (show n > 1 by omega)
    nlinarith
  · have hpow : n + 1 ≤ 2 ^ Nat.clog 2 n := by
      have hle := Nat.le_pow_clog Nat.one_lt_two n
      omega
    have hpowR : (n : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.clog 2 n := by exact_mod_cast hpow
    nlinarith [show (n : ℝ) > 0 by positivity]

end Real
