/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Arithmetic for the number of compressed tuples -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.CompressionArith

open Polynomial Finset

/-- A polynomial with natural coefficients is dominated by a power of `x + 1`. -/
lemma poly_le_pow (p : ℕ[X]) : ∃ a g : ℕ, ∀ x, p.eval x ≤ a * (x + 1) ^ g := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i, p.natDegree, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  apply Nat.mul_le_mul_left
  calc x ^ i ≤ (x + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ x) i
    _ ≤ (x + 1) ^ p.natDegree := Nat.pow_le_pow_right (Nat.succ_pos x) hi'

lemma eval_mono (p : ℕ[X]) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Polynomials are eventually dominated by `2 ^ k`. -/
lemma exists_dom (c g : ℕ) : ∃ k : ℕ, c * (k + 1) ^ g + 1 ≤ 2 ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt g (r := (2 : ℝ)) (by norm_num)
  have hpos : (0 : ℝ) < 1 / (2 * c + 2) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 h).2 _ hpos)
  have h1 := hN (N + 1) (Nat.le_succ N)
  have hB : (0 : ℝ) < 2 ^ (N + 1) := by positivity
  have h3 : (0 : ℝ) < 2 * c + 2 := by positivity
  have h2 : ((N + 1 : ℕ) : ℝ) ^ g * (2 * c + 2) < 2 ^ (N + 1) := by
    have := (div_lt_div_iff₀ hB h3).mp h1
    linarith
  have h4 : (N + 1) ^ g * (2 * c + 2) < 2 ^ (N + 1) := by exact_mod_cast h2
  refine ⟨N, ?_⟩
  have hX : 1 ≤ (N + 1) ^ g := Nat.one_le_pow _ _ (Nat.succ_pos N)
  rw [pow_succ] at h4
  nlinarith

lemma two_pow_size_le (n : ℕ) (hn : 0 < n) : 2 ^ Nat.size n ≤ 2 * n := by
  have h1 : 2 ^ (Nat.size n - 1) ≤ n := by
    have := Nat.size_pos.mpr hn
    exact Nat.lt_size.mp (by omega)
  have h2 : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
    have := Nat.size_pos.mpr hn
    rw [← pow_succ']; congr 1; omega
  omega

lemma size_le_self (n : ℕ) : Nat.size n ≤ n := by
  rw [Nat.size_le]
  exact Nat.lt_two_pow_self

/-- **The number of compressed tuples.** For every polynomial `p` there are exponents `e m`
with `p (4 (e m + 1 + m) + 4) + 1 ≤ 2 ^ e m` and `2 ^ e m` polynomially bounded in `m`. -/
theorem exists_T (p : ℕ[X]) :
    ∃ (e : ℕ → ℕ) (C g : ℕ), (∀ m, p.eval (4 * (e m + 1 + m) + 4) + 1 ≤ 2 ^ e m) ∧
      ∀ m, 2 ^ e m ≤ C * (m + 1) ^ g := by
  obtain ⟨a, g, hpg⟩ := poly_le_pow p
  obtain ⟨k, hk⟩ := exists_dom (a * (4 * g + 17) ^ g) g
  refine ⟨fun m => (g + 2) * Nat.size (m + 1) + k, 2 ^ k * 2 ^ (g + 2), g + 2, ?_, ?_⟩
  · intro m
    set n := m + 1 with hn
    have hn0 : 0 < n := Nat.succ_pos m
    set s := Nat.size n with hs
    have hns : n < 2 ^ s := Nat.lt_size_self n
    have hsn : s ≤ n := size_le_self n
    set e := (g + 2) * s + k with he
    have hB : 4 * (e + 1 + m) + 4 + 1 ≤ (4 * g + 17) * (k + 1) * n := by
      have h1 : e ≤ (g + 2) * n + k := by
        have := Nat.mul_le_mul_left (g + 2) hsn
        omega
      have h2 : 4 * (e + 1 + m) + 4 + 1 ≤ (4 * g + 12) * n + 4 * k + 5 := by
        have : 4 * e ≤ 4 * ((g + 2) * n + k) := by omega
        nlinarith
      have h3 : (4 * g + 12) * n + 4 * k + 5 ≤ (4 * g + 17) * (k + 1) * n := by
        have hk1 : k ≤ k * n := Nat.le_mul_of_pos_right k hn0
        have hk2 : 0 ≤ g * k * n := Nat.zero_le _
        have hk3 : 0 ≤ g * n := Nat.zero_le _
        nlinarith
      omega
    have h4 : p.eval (4 * (e + 1 + m) + 4) + 1 ≤
        (a * (4 * g + 17) ^ g * (k + 1) ^ g + 1) * n ^ g := by
      have h5 : (4 * (e + 1 + m) + 4 + 1) ^ g ≤ ((4 * g + 17) * (k + 1) * n) ^ g :=
        Nat.pow_le_pow_left hB g
      have h6 := hpg (4 * (e + 1 + m) + 4)
      have hng : 1 ≤ n ^ g := Nat.one_le_pow _ _ hn0
      calc p.eval (4 * (e + 1 + m) + 4) + 1
          ≤ a * (4 * (e + 1 + m) + 4 + 1) ^ g + 1 := by omega
        _ ≤ a * ((4 * g + 17) * (k + 1) * n) ^ g + 1 := by
            have := Nat.mul_le_mul_left a h5
            omega
        _ = a * (4 * g + 17) ^ g * (k + 1) ^ g * n ^ g + 1 := by
            rw [mul_pow, mul_pow]; ring
        _ ≤ (a * (4 * g + 17) ^ g * (k + 1) ^ g + 1) * n ^ g := by nlinarith
    have h7 : (a * (4 * g + 17) ^ g * (k + 1) ^ g + 1) * n ^ g ≤ 2 ^ k * n ^ g :=
      Nat.mul_le_mul_right _ hk
    have h8 : 2 ^ k * n ^ g ≤ 2 ^ k * (2 ^ s) ^ (g + 2) := by
      apply Nat.mul_le_mul_left
      calc n ^ g ≤ n ^ (g + 2) := Nat.pow_le_pow_right hn0 (by omega)
        _ ≤ (2 ^ s) ^ (g + 2) := Nat.pow_le_pow_left hns.le _
    have h9 : 2 ^ e = 2 ^ k * (2 ^ s) ^ (g + 2) := by
      rw [he, pow_add, ← pow_mul, mul_comm]; ring
    calc p.eval (4 * (e + 1 + m) + 4) + 1 ≤ _ := h4
      _ ≤ _ := h7
      _ ≤ _ := h8
      _ = 2 ^ e := h9.symm
  · intro m
    set n := m + 1
    have hn0 : 0 < n := Nat.succ_pos m
    have h1 := two_pow_size_le n hn0
    calc 2 ^ ((g + 2) * Nat.size n + k) = 2 ^ k * (2 ^ Nat.size n) ^ (g + 2) := by
          rw [pow_add, ← pow_mul, mul_comm]; ring
      _ ≤ 2 ^ k * (2 * n) ^ (g + 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = 2 ^ k * 2 ^ (g + 2) * n ^ (g + 2) := by rw [mul_pow]; ring

/-- A function is polynomially bounded. -/
def PB (f : ℕ → ℕ) : Prop := ∃ p : ℕ[X], ∀ n, f n ≤ p.eval n

lemma PB.const (c : ℕ) : PB fun _ => c := ⟨Polynomial.C c, fun n => by simp⟩

lemma PB.id : PB fun n => n := ⟨Polynomial.X, fun n => by simp⟩

lemma PB.add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB fun n => f n + g n := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun n => by rw [Polynomial.eval_add]; exact Nat.add_le_add (hp n) (hq n)⟩

lemma PB.mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB fun n => f n * g n := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun n => by rw [Polynomial.eval_mul]; exact Nat.mul_le_mul (hp n) (hq n)⟩

lemma PB.pow {f : ℕ → ℕ} (hf : PB f) (k : ℕ) : PB fun n => f n ^ k := by
  induction k with
  | zero => simpa using PB.const 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

lemma PB.comp {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB fun n => f (g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p.comp q, fun n => by
    rw [Polynomial.eval_comp]
    exact (hp (g n)).trans (eval_mono p (hq n))⟩

lemma PB.mono {f g : ℕ → ℕ} (hg : PB g) (h : ∀ n, f n ≤ g n) : PB f := by
  obtain ⟨p, hp⟩ := hg
  exact ⟨p, fun n => (h n).trans (hp n)⟩

end Cslib.Complexity.PermutationConsensus.CompressionArith
