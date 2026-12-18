/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HybridPrimeDivisorBoundsRamifiedBoundPrimeDivisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Tests for the ramified bound for prime divisors of `x ^ n - 1`

We instantiate `MetaMathlibExt.ramified_bound_prime_divisors` at `n = 3` (a single prime
factor `p_1 = 3` with `a_1 = 1`), where `3` is the second prime outside the class `1 mod 3`, on a divisible
instance (`x = 4`, where `3 ∣ 4 ^ 3 - 1`), deriving `K 0 = K 1 = 1` and the sharp
bound `1 + 3 * (3 ^ 1 * 7) ≤ 4 ^ 3`, and two non-divisible instances: `x = 2`, where
`2 ^ 3 - 1 = 7`, and `x = 11`, where `11 ^ 3 - 1 = 2 * 5 * 7 * 19`. The `x = 11` example
derives `K 0 = 2`, `K 1 = 2` from the theorem's sum and bounds at `t = 0` and `t = 1`,
resolves the skipped block to `2 * 5`, and derives `1 + (2 * 5) * (7 * 13) ≤ 1331`. A further
instance at `n = 2 * 3 ^ 2` with `α = 2` exercises
`τ = 1` (so `3 ≡ 1 (mod 2)` puts `3` in `Π^1` at position `b = 0`) and `a_α = 2`, using the
conclusion at both `t = 0` and `t = m`.
-/

namespace MathlibExtTest.NumberTheory.HybridPrimeDivisorBoundsRamifiedBoundPrimeDivisors

open MetaMathlibExt

-- `True` matches the simp normal form of the `0 = 0` disjunct below.
private abbrev P0 : ℕ → Prop := fun ρ => ρ.Prime ∧
  (True ∨ Nat.ModEq 3 ρ 1) ∧ ∀ s ∈ Finset.Ioc 0 1, ¬ Nat.ModEq 3 ρ 1

private abbrev P1 : ℕ → Prop := fun ρ => ρ.Prime ∧
  (1 = 0 ∨ Nat.ModEq 3 ρ 1) ∧ ∀ s ∈ Finset.Ioc 1 1, ¬ Nat.ModEq 3 ρ 1

private theorem hp_test : ∀ i ∈ Finset.Icc 1 1, ((fun _ => 3) i).Prime := by
  intro i _
  exact Nat.prime_three

private theorem hmono_test :
    StrictMonoOn ((fun _ => 3) : ℕ → ℕ) ↑(Finset.Icc 1 1) := by
  intro a ha b hb hlt
  simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
  omega

private theorem ha_test : ∀ i ∈ Finset.Icc 1 1, 0 < (fun _ => 1) i := by
  intro i _
  exact zero_lt_one

private theorem hα_test : 1 ∈ Finset.Icc 1 1 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩

private theorem hr_test : Nat.nth (fun ρ => ρ.Prime ∧
    (0 = 0 ∨ Nat.ModEq 3 ρ 1) ∧ ∀ s ∈ Finset.Ioc 0 1, ¬ Nat.ModEq 3 ρ 1) 1 = 3 := by
  have hcount : Nat.count (fun ρ => ρ.Prime ∧
      (0 = 0 ∨ Nat.ModEq 3 ρ 1) ∧ ∀ s ∈ Finset.Ioc 0 1, ¬ Nat.ModEq 3 ρ 1) 3 = 1 := by
    decide
  have hP3 : (fun ρ => ρ.Prime ∧
      (0 = 0 ∨ Nat.ModEq 3 ρ 1) ∧ ∀ s ∈ Finset.Ioc 0 1, ¬ Nat.ModEq 3 ρ 1) 3 := by
    refine ⟨Nat.prime_three, Or.inl rfl, ?_⟩
    intro s hs
    have hs1 : s = 1 := by
      have hmem := Finset.mem_Ioc.mp hs
      omega
    subst hs1
    decide
  have hnth := Nat.nth_count (p := fun ρ => ρ.Prime ∧
    (0 = 0 ∨ Nat.ModEq 3 ρ 1) ∧ ∀ s ∈ Finset.Ioc 0 1, ¬ Nat.ModEq 3 ρ 1) hP3
  rw [hcount] at hnth
  exact hnth

private theorem hexp_test :
    (∏ i ∈ Finset.Icc 1 1, (fun _ => 3) i ^ (fun _ => 1) i) = 3 := by decide

private theorem hnth_P0_0 : Nat.nth P0 0 = 2 := by
  have hcount : Nat.count P0 2 = 0 := by decide
  have hm : P0 2 := by decide
  have hnth := Nat.nth_count (p := P0) hm
  rw [hcount] at hnth
  exact hnth

private theorem hnth_P0_2 : Nat.nth P0 2 = 5 := by
  have hcount : Nat.count P0 5 = 2 := by decide
  have hm : P0 5 := by decide
  have hnth := Nat.nth_count (p := P0) hm
  rw [hcount] at hnth
  exact hnth

private theorem hnth_P0_3 : Nat.nth P0 3 = 11 := by
  have hcount : Nat.count P0 11 = 3 := by decide
  have hm : P0 11 := by decide
  have hnth := Nat.nth_count (p := P0) hm
  rw [hcount] at hnth
  exact hnth

private theorem hnth_P0_4 : Nat.nth P0 4 = 17 := by
  have hcount : Nat.count P0 17 = 4 := by decide
  have hm : P0 17 := by decide
  have hnth := Nat.nth_count (p := P0) hm
  rw [hcount] at hnth
  exact hnth

private theorem hnth_P1_2 : Nat.nth P1 2 = 19 := by
  have hcount : Nat.count P1 19 = 2 := by decide
  have hm : P1 19 := by decide
  have hnth := Nat.nth_count (p := P1) hm
  rw [hcount] at hnth
  exact hnth

private theorem hnth_P1_3 : Nat.nth P1 3 = 31 := by
  have hcount : Nat.count P1 31 = 3 := by decide
  have hm : P1 31 := by decide
  have hnth := Nat.nth_count (p := P1) hm
  rw [hcount] at hnth
  exact hnth

private theorem hnth_P1_0 : Nat.nth P1 0 = 7 := by
  have hcount : Nat.count P1 7 = 0 := by decide
  have hm : P1 7 := by decide
  have hnth := Nat.nth_count (p := P1) hm
  rw [hcount] at hnth
  exact hnth

private theorem hnth_P1_1 : Nat.nth P1 1 = 13 := by
  have hcount : Nat.count P1 13 = 1 := by decide
  have hm : P1 13 := by decide
  have hnth := Nat.nth_count (p := P1) hm
  rw [hcount] at hnth
  exact hnth

example : ∃ K : ℕ → ℕ, K 0 + K 1 = 2 ∧ K 0 = 1 ∧ K 1 = 1 ∧ K 0 ≤ 1 ∧
    1 + 3 * (3 ^ 1 * 7) ≤ 4 ^ 3 := by
  have hmain := ramified_bound_prime_divisors 1 (fun _ => 3) (fun _ => 1)
    hp_test hmono_test ha_test (x := 4) (by decide) (α := 1) hα_test
  obtain ⟨K, hsum, _, hcase⟩ := hmain 0 (Nat.zero_le 1) 1 hr_test
  have hdiv4 : (fun _ => 3) 1 ∣
      4 ^ (∏ i ∈ Finset.Icc 1 1, (fun _ => 3) i ^ (fun _ => 1) i) - 1 := by
    decide
  rw [ite_eq_left hdiv4] at hcase
  obtain ⟨hk0, hbound⟩ := hcase
  have hcard : (4 ^ 3 - 1).primeFactors.card = 2 := by
    have hfactor : 4 ^ 3 - 1 = 3 * 3 * 7 := by decide
    rw [hfactor, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide)]
    simp only [Nat.Prime.primeFactors Nat.prime_three,
      Nat.Prime.primeFactors (by decide : Nat.Prime 7)]
    decide
  have hsum2 : K 0 + K 1 = 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    rw [hexp_test, hcard] at hsum
    omega
  have hb0 := hbound 0 (Nat.zero_le 1)
  have hb1 := hbound 1 le_rfl
  have hexp0 : (∏ s ∈ Finset.Icc 1 0, (fun _ => 3) s ^ (fun _ => 1) s) = 1 := by
    decide
  rw [hexp0] at hb0
  rw [hexp_test] at hb1
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    ite_true, pow_one] at hb0 hb1
  rw [ite_eq_right (by decide : ¬ (1 : ℕ) = 0)] at hb1
  have hnth_P0_1 : Nat.nth P0 1 = 3 := by
    simpa only [eq_self_iff_true] using hr_test
  have hK0 : K 0 = 1 := by
    have hcases : K 0 = 1 ∨ K 0 = 2 := by omega
    rcases hcases with hk | hk
    · exact hk
    · rw [hk, ite_eq_right (by decide : ¬ (2 : ℕ) ≤ 1)] at hb0
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
        hnth_P0_0, hnth_P0_1] at hb0
      omega
  have hK1 : K 1 = 1 := by omega
  have hK0le : K 0 ≤ 1 := by omega
  rw [ite_eq_left hK0le, hK0, hK1] at hb1
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    hnth_P1_0] at hb1
  exact ⟨K, hsum2, hK0, hK1, hK0le, hb1⟩

example : ∃ K : ℕ → ℕ, K 0 + K 1 = (2 ^ 3 - 1).primeFactors.card ∧
    0 < Nat.nth (fun ρ => ρ.Prime ∧
      (0 = 0 ∨ Nat.ModEq 3 ρ 1) ∧ ∀ s ∈ Finset.Ioc 0 1, ¬ Nat.ModEq 3 ρ 1) (K 0) ∧
    1 + (if True ∧ 1 < K 0
      then ∏ i ∈ (Finset.range (K 0 + 1)).erase 1, Nat.nth P0 i
      else ∏ i ∈ Finset.range (K 0), Nat.nth P0 i) *
    (∏ i ∈ Finset.range (K 1), Nat.nth P1 i) ≤ 2 ^ 3 := by
  have hmain := ramified_bound_prime_divisors 1 (fun _ => 3) (fun _ => 1)
    hp_test hmono_test ha_test (x := 2) (by decide) (α := 1) hα_test
  obtain ⟨K, hsum, _, hcase⟩ := hmain 0 (Nat.zero_le 1) 1 hr_test
  have hndiv2 : ¬ ((fun _ => 3) 1 ∣
      2 ^ (∏ i ∈ Finset.Icc 1 1, (fun _ => 3) i ^ (fun _ => 1) i) - 1) := by
    decide
  rw [ite_eq_right hndiv2] at hcase
  obtain ⟨hrpos, hbound⟩ := hcase
  refine ⟨K, ?_, hrpos, ?_⟩
  · have h := hsum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    rw [hexp_test] at h
    omega
  · have hb1 := hbound 1 le_rfl
    rw [hexp_test] at hb1
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at hb1
    have h10 : ¬ ((1 : ℕ) = 0 ∧ 1 < K 0) := fun h => (by decide : ¬ (1 : ℕ) = 0) h.1
    rw [ite_eq_right h10] at hb1
    exact hb1

example : ∃ K : ℕ → ℕ, K 0 = 2 ∧ K 1 = 2 ∧
    0 < Nat.nth P0 (K 0) ∧
    (∏ i ∈ (Finset.range (K 0 + 1)).erase 1, Nat.nth P0 i) = 2 * 5 ∧
    1 + (2 * 5) * (7 * 13) ≤ 11 ^ 3 := by
  have hmain := ramified_bound_prime_divisors 1 (fun _ => 3) (fun _ => 1)
    hp_test hmono_test ha_test (x := 11) (by decide) (α := 1) hα_test
  obtain ⟨K, hsum, _, hcase⟩ := hmain 0 (Nat.zero_le 1) 1 hr_test
  have hndiv11 : ¬ ((fun _ => 3) 1 ∣
      11 ^ (∏ i ∈ Finset.Icc 1 1, (fun _ => 3) i ^ (fun _ => 1) i) - 1) := by
    decide
  rw [ite_eq_right hndiv11] at hcase
  obtain ⟨hrpos, hbound⟩ := hcase
  have hcard : (11 ^ 3 - 1).primeFactors.card = 4 := by
    have hfactor : 11 ^ 3 - 1 = 2 * 5 * 7 * 19 := by decide
    rw [hfactor, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide : Nat.Prime 2),
      Nat.Prime.primeFactors (by decide : Nat.Prime 5),
      Nat.Prime.primeFactors (by decide : Nat.Prime 7),
      Nat.Prime.primeFactors (by decide : Nat.Prime 19)]
    decide
  have hsum4 : K 0 + K 1 = 4 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    rw [hexp_test, hcard] at hsum
    omega
  have hb0 := hbound 0 (Nat.zero_le 1)
  have hb1 := hbound 1 le_rfl
  rw [hexp_test] at hb1
  have hexp0 : (∏ s ∈ Finset.Icc 1 0, (fun _ => 3) s ^ (fun _ => 1) s) = 1 := by
    decide
  rw [hexp0] at hb0
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_one] at hb0 hb1
  have h10 : ¬ ((1 : ℕ) = 0 ∧ 1 < K 0) := fun h => (by decide : ¬ (1 : ℕ) = 0) h.1
  rw [ite_eq_right h10] at hb1
  have hK0le : K 0 ≤ 4 := by omega
  have hK0 : K 0 = 2 := by
    have hcases : K 0 = 0 ∨ K 0 = 1 ∨ K 0 = 2 ∨ K 0 = 3 ∨ K 0 = 4 := by omega
    rcases hcases with hk | hk | hk | hk | hk
    · have hk1 : K 1 = 4 := by omega
      rw [hk, hk1, ite_eq_right (by decide : ¬ (True ∧ 1 < (0 : ℕ)))] at hb1
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
        hnth_P1_0, hnth_P1_1, hnth_P1_2, hnth_P1_3] at hb1
      omega
    · have hk1 : K 1 = 3 := by omega
      rw [hk, hk1, ite_eq_right (by decide : ¬ (True ∧ 1 < (1 : ℕ)))] at hb1
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
        hnth_P0_0, hnth_P1_0, hnth_P1_1, hnth_P1_2] at hb1
      omega
    · exact hk
    · rw [hk, ite_eq_left (by decide : True ∧ 1 < (3 : ℕ))] at hb0
      have herase : (Finset.range (3 + 1)).erase 1 = {0, 2, 3} := by decide
      rw [herase, Finset.prod_insert (by decide : (0 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
        Finset.prod_singleton, hnth_P0_0, hnth_P0_2, hnth_P0_3] at hb0
      omega
    · rw [hk, ite_eq_left (by decide : True ∧ 1 < (4 : ℕ))] at hb0
      have herase : (Finset.range (4 + 1)).erase 1 = {0, 2, 3, 4} := by decide
      rw [herase, Finset.prod_insert (by decide : (0 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
        Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
        Finset.prod_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
        Finset.prod_singleton, hnth_P0_0, hnth_P0_2, hnth_P0_3, hnth_P0_4] at hb0
      omega
  have hK1 : K 1 = 2 := by omega
  have hskip : 1 < K 0 := by omega
  have hblock0 : (∏ i ∈ (Finset.range (K 0 + 1)).erase 1, Nat.nth P0 i) = 2 * 5 := by
    rw [hK0]
    have herase : (Finset.range (2 + 1)).erase 1 = {0, 2} := by decide
    rw [herase, Finset.prod_insert (by decide : (0 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.prod_singleton, hnth_P0_0, hnth_P0_2]
  have hblock1 : (∏ i ∈ Finset.range (K 1), Nat.nth P1 i) = 7 * 13 := by
    rw [hK1]
    have hrange : Finset.range 2 = {0, 1} := by decide
    rw [hrange, Finset.prod_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
      Finset.prod_singleton, hnth_P1_0, hnth_P1_1]
  rw [ite_eq_left ⟨trivial, hskip⟩, hblock0, hblock1] at hb1
  have hrpos0 : 0 < Nat.nth P0 (K 0) := by
    simpa only [eq_self_iff_true] using hrpos
  exact ⟨K, hK0, hK1, hrpos0, hblock0, hb1⟩

private abbrev p2 : ℕ → ℕ := fun i => if i = 1 then 2 else 3

private abbrev a2 : ℕ → ℕ := fun i => if i = 1 then 1 else 2

private abbrev Q0 : ℕ → Prop := fun ρ => ρ.Prime ∧
  (True ∨ Nat.ModEq (p2 0) ρ 1) ∧ ∀ s ∈ Finset.Ioc 0 2, ¬ Nat.ModEq (p2 s) ρ 1

private abbrev Q1 : ℕ → Prop := fun ρ => ρ.Prime ∧
  (1 = 0 ∨ Nat.ModEq (p2 1) ρ 1) ∧ ∀ s ∈ Finset.Ioc 1 2, ¬ Nat.ModEq (p2 s) ρ 1

private abbrev Q2 : ℕ → Prop := fun ρ => ρ.Prime ∧
  (2 = 0 ∨ Nat.ModEq (p2 2) ρ 1) ∧ ∀ s ∈ Finset.Ioc 2 2, ¬ Nat.ModEq (p2 s) ρ 1

private theorem hp2_test : ∀ i ∈ Finset.Icc 1 2, (p2 i).Prime := by
  decide

private theorem hmono2_test :
    StrictMonoOn p2 ↑(Finset.Icc 1 2) := by
  intro a ha b hb hlt
  simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
  have ha1 : a = 1 := by omega
  have hb2 : b = 2 := by omega
  subst ha1 hb2
  decide

private theorem ha2_test : ∀ i ∈ Finset.Icc 1 2, 0 < a2 i := by
  decide

private theorem hα2_test : 2 ∈ Finset.Icc 1 2 := by decide

private theorem hexp2_test :
    (∏ i ∈ Finset.Icc 1 2, p2 i ^ a2 i) = 18 := by decide

private theorem hr2_test : Nat.nth (fun ρ => ρ.Prime ∧
    (1 = 0 ∨ Nat.ModEq (p2 1) ρ 1) ∧ ∀ s ∈ Finset.Ioc 1 2, ¬ Nat.ModEq (p2 s) ρ 1) 0 = p2 2 := by
  have hcount : Nat.count (fun ρ => ρ.Prime ∧
      (1 = 0 ∨ Nat.ModEq (p2 1) ρ 1) ∧ ∀ s ∈ Finset.Ioc 1 2, ¬ Nat.ModEq (p2 s) ρ 1) 3 = 0 := by
    decide
  have hP3 : (fun ρ => ρ.Prime ∧
      (1 = 0 ∨ Nat.ModEq (p2 1) ρ 1) ∧ ∀ s ∈ Finset.Ioc 1 2, ¬ Nat.ModEq (p2 s) ρ 1) 3 := by
    refine ⟨Nat.prime_three, Or.inr ?_, ?_⟩
    · decide
    · intro s hs
      have hs2 : s = 2 := by
        have hmem := Finset.mem_Ioc.mp hs
        omega
      subst hs2
      decide
  have hnth := Nat.nth_count (p := fun ρ => ρ.Prime ∧
    (1 = 0 ∨ Nat.ModEq (p2 1) ρ 1) ∧ ∀ s ∈ Finset.Ioc 1 2, ¬ Nat.ModEq (p2 s) ρ 1) hP3
  rw [hcount] at hnth
  have hp2 : p2 2 = 3 := by decide
  rw [hp2]
  exact hnth

example : ∃ K : ℕ → ℕ, K 0 + K 1 + K 2 = (2 ^ 18 - 1).primeFactors.card ∧ 0 < K 1 ∧
    (1 + ∏ i ∈ Finset.range (K 0), Nat.nth Q0 i ≤ 2) ∧
    1 + (∏ i ∈ Finset.range (K 0), Nat.nth Q0 i) *
      (∏ i ∈ Finset.range (K 1), Nat.nth Q1 i) *
      (3 ^ 2 * ∏ i ∈ Finset.range (K 2), Nat.nth Q2 i) ≤ 2 ^ 18 := by
  have hmain := ramified_bound_prime_divisors 2 p2 a2
    hp2_test hmono2_test ha2_test (x := 2) (by decide) (α := 2) hα2_test
  obtain ⟨K, hsum, _, hcase⟩ := hmain 1 (by decide) 0 hr2_test
  have hdiv : p2 2 ∣ 2 ^ (∏ i ∈ Finset.Icc 1 2, p2 i ^ a2 i) - 1 := by
    rw [hexp2_test]
    decide
  rw [ite_eq_left hdiv] at hcase
  obtain ⟨hk1, hbound⟩ := hcase
  refine ⟨K, ?_, hk1, ?_, ?_⟩
  · have h := hsum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    rw [hexp2_test] at h
    omega
  · have hb0 := hbound 0 (Nat.zero_le 2)
    rw [show (∏ s ∈ Finset.Icc 1 0, p2 s ^ a2 s) = 1 from by decide] at hb0
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_one] at hb0
    rw [ite_eq_right (by decide : ¬ (0 : ℕ) = 1)] at hb0
    rw [ite_eq_right (by decide : ¬ (0 : ℕ) = 2)] at hb0
    exact hb0
  · have hb2 := hbound 2 le_rfl
    rw [hexp2_test] at hb2
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      ite_true] at hb2
    rw [ite_eq_right (by decide : ¬ (0 : ℕ) = 1)] at hb2
    rw [ite_eq_right (by decide : ¬ (0 : ℕ) = 2)] at hb2
    rw [ite_eq_right (by decide : ¬ (2 : ℕ) = 1)] at hb2
    have hp2 : p2 2 = 3 := by decide
    have ha2 : a2 2 = 2 := by decide
    rw [hp2, ha2, ite_eq_right (by omega : ¬ K 1 ≤ 0)] at hb2
    exact hb2

end MathlibExtTest.NumberTheory.HybridPrimeDivisorBoundsRamifiedBoundPrimeDivisors
