/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Irrationality of reciprocal factorial powers

## References

* A. B. Mingarelli, [*Abstract factorials*](https://arxiv.org/pdf/0705.4299v3#page=12),
  Theorem 28, p. 12.
-/

open Finset

/-- **Series of reciprocal factorial powers.** For each positive integer $k$, the real sum
$\sum_{n=0}^{\infty}1/(n!)^k$ is irrational.

Source: A. B. Mingarelli, [*Abstract factorials*](https://arxiv.org/pdf/0705.4299v3#page=12),
Theorem 28, p. 12, specialized to one ordinary factorial and exponent $k$. -/
public theorem irrational_tsum_one_div_factorial_pow {k : ℕ} (hk : 0 < k) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ) ^ k) := by
  let D (n : ℕ) := n.factorial ^ k
  let f (n : ℕ) := (1 : ℝ) / (D n : ℝ)
  have dp (n : ℕ) : 0 < D n := Nat.pow_pos (Nat.factorial_pos _)
  have fp (n : ℕ) : 0 < f n := one_div_pos.mpr (Nat.cast_pos.mpr (dp n))
  have hs : Summable f := by
    refine Summable.of_nonneg_of_le (fun n ↦ (fp n).le) (f := fun n : ℕ ↦ 1 / (n.factorial : ℝ))
      (fun n ↦ ?_) (by simpa using Real.summable_pow_div_factorial 1)
    apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos _))
    exact_mod_cast (Nat.le_self_pow hk.ne' n.factorial)
  simp_rw [← Nat.cast_pow]
  change Irrational (∑' n, f n)
  rintro ⟨q, hq⟩
  let N := q.den + 2
  have hd : q.den ∣ D N := (Nat.dvd_factorial q.den_pos (by dsimp [N]; omega)).trans
    (dvd_pow_self _ hk.ne')
  let B := ∑ i ∈ range (N + 1), D N / D i
  have hscl : (D N : ℝ) * (∑ i ∈ range (N + 1), f i) = B := by
    dsimp only [B]; rw [mul_sum, Nat.cast_sum]
    apply sum_congr rfl; intro i hi
    obtain ⟨d, he⟩ := pow_dvd_pow_of_dvd
      (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (mem_range.mp hi))) k
    change D N = D i * d at he
    have hd' : D N / D i = d := Nat.div_eq_of_eq_mul_right (dp i) he
    rw [hd', he]; dsimp only [f]; push_cast; field_simp [Nat.ne_of_gt (dp i)]
  have hq' : (D N : ℝ) * (∑' n, f n) = ((D N / q.den : ℕ) : ℝ) * q.num := by
    rw [← hq, Rat.cast_def]; field_simp [q.den_ne_zero]
    have H : (((D N / q.den : ℕ) : ℝ) * q.den) = D N := by exact_mod_cast Nat.div_mul_cancel hd
    linear_combination -(q.num : ℝ) * H
  have grow (j : ℕ) : (N + 1) * D N * 2 ^ j ≤ D (j + (N + 1)) := by
    have step (i : ℕ) : (i + 1) * D i ≤ D (i + 1) := by
      dsimp only [D]; rw [Nat.factorial_succ, mul_pow]
      gcongr; exact Nat.le_self_pow hk.ne' _
    induction j with
    | zero => simpa using step N
    | succ j ih =>
      have hi : 2 ≤ j + (N + 1) + 1 := by omega
      have := Nat.mul_le_mul hi ih
      rw [pow_succ, show j + 1 + (N + 1) = (j + (N + 1)) + 1 by omega]
      apply le_trans _ (step _)
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this
  let tail := ∑' j : ℕ, f (j + (N + 1))
  have hst := (summable_nat_add_iff (f := f) (N + 1)).mpr hs
  have hpos : 0 < (D N : ℝ) * tail := mul_pos (Nat.cast_pos.mpr (dp _))
    (hst.tsum_pos (fun _ ↦ (fp _).le) 0 (fp _))
  have hle : (D N : ℝ) * tail ≤ 2 / (N + 1 : ℕ) := by
    have hhalf := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
    have hterm (j : ℕ) : (D N : ℝ) * f (j + (N + 1)) ≤ (1 / (N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j := by
      dsimp only [f]; rw [one_div (2 : ℝ), inv_pow]
      have h := grow j
      have hcast : ((N + 1 : ℕ) : ℝ) * D N * 2 ^ j ≤ D (j + (N + 1)) := by exact_mod_cast h
      have hpos' : (0 : ℝ) < D (j + (N + 1)) := Nat.cast_pos.mpr (dp _)
      field_simp; linarith only [hcast]
    have H := (hst.mul_left (D N : ℝ)).tsum_le_tsum hterm (hhalf.mul_left _)
    have geo : (∑' j : ℕ, (1 / 2 : ℝ) ^ j) = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    rw [tsum_mul_left, tsum_mul_left, geo] at H
    simpa [tail, div_eq_mul_inv, mul_comm] using H
  have hlt : (D N : ℝ) * tail < 1 := hle.trans_lt <| (div_lt_one (by positivity)).mpr
    (by exact_mod_cast (show 2 < N + 1 by dsimp [N]; omega))
  have H := hs.sum_add_tsum_nat_add (N + 1)
  change _ + tail = _ at H
  let K : ℤ := ((D N / q.den : ℕ) : ℤ) * q.num - B
  have e : (K : ℝ) = (D N : ℝ) * tail := by
    dsimp only [K]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linear_combination -(D N : ℝ) * H + hscl - hq'
  rw [← e] at hpos hlt
  have hk₀ : (0 : ℤ) < K := by exact_mod_cast hpos
  have hk₁ : K < (1 : ℤ) := by exact_mod_cast hlt
  omega
