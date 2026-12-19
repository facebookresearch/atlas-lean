/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# First resonance of a normalized two-dimensional logarithmic gauge
-/
namespace SmallPrimeGaugeResonance
open Finset Matrix
private abbrev I :=
  Fin 29

private def minusOne (i : I) : ℕ :=
  #[4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60, 66, 70, 72, 78, 82, 88,
        96, 100, 102, 106, 108, 112, 126].getD
    i.val 4

private def p (i : I) : ℕ :=
  minusOne i + 1

private abbrev K (i : I) :=
  ZMod (p i)

private lemma prime (i : I) : (p i).Prime := by fin_cases i <;> decide

private instance instGaugeField (i : I) : Fact (p i).Prime :=
  ⟨prime i⟩

private abbrev M (R : Type*) :=
  Matrix (Fin 2) (Fin 2) R

private def leftA {R : Type*} [Semiring R] : M R :=
  !![0, 1; 0, 0]

private def resB {R : Type*} [Semiring R] (l : R) : M R :=
  !![0, 0; l, 0]

private def adA {R : Type*} [Ring R] (a : M R) : M R :=
  leftA * a - a * leftA

private def solve {R : Type*} [Field R] (z : R) (s : M R) : M R :=
  z⁻¹ • s + (z⁻¹) ^ 2 • adA s + (z⁻¹) ^ 3 • adA (adA s)

private lemma adFormula {R : Type*} [CommRing R] (a : M R) :
    adA a = !![a 1 0, a 1 1 - a 0 0; 0, -a 1 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adA, leftA, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma zeroThird {R : Type*} [CommRing R] (a : M R) : adA (adA (adA a)) = 0 := by
  rw [adFormula a, adFormula, adFormula]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma solveIff {R : Type*} [Field R] (z : R) (hz : z ≠ 0) (s a : M R) :
    z • a = adA a + s ↔ a = solve z s := by
  have aa (a : M R) : adA (z • a) = z • adA a := by
    simp only [adA, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have ab (a b : M R) : adA (a + b) = adA a + adA b := by unfold adA; noncomm_ring
  constructor
  · intro e; have e1 := congrArg adA e; rw [aa, ab] at e1; have e2 := congrArg adA e1
    rw [aa, ab, zeroThird, zero_add] at e2
    have h2 : adA (adA a) = z⁻¹ • adA (adA s) := by rw [← e2, inv_smul_smul₀ hz]
    have h1 : adA a = z⁻¹ • (adA (adA a) + adA s) := by rw [← e1, inv_smul_smul₀ hz]
    rw [show a = z⁻¹ • (adA a + s) by
    rw [← e, inv_smul_smul₀ hz]]; rw [h1, h2]
    simp only [solve, smul_add, smul_smul]; module
  · rintro rfl; ext i j
    fin_cases i <;> fin_cases j <;>
          simp [solve, adFormula, Matrix.smul_apply, smul_eq_mul] <;>
        field_simp <;>
      ring

private def Pn {R : Type*} [Field R] (l : R) : ℕ → M R
  | 0 => 1
  | n + 1 => solve (n + 1 : R) (resB l * ∑ j : Fin (n + 1), Pn l j.val)
termination_by n => n

private lemma coeff (i : I) (l : K i) {n : ℕ} (hn : 0 < n) (hh : n < p i) :
    (n : K i) • Pn l n = adA (Pn l n) + resB l * ∑ j : Fin n, Pn l j.val := by
  have nz : (n : K i) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn hh
  apply (solveIff _ nz ..).mpr; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Pn, Nat.cast_succ]

private def agrees {R : Type*} [Field R] (l : R) (n : ℕ) (a : ℕ → M R) : Prop :=
  a 0 = 1 ∧
    ∀ j : ℕ, 0 < j → j ≤ n → (j : R) • a j = adA (a j) + resB l * ∑ k : Fin j, a k.val

private lemma uniqueLow (i : I) (l : K i) (a : ℕ → M (K i)) (h : agrees l (p i - 1) a)
    (n : ℕ) (hh : n < p i) : a n = Pn l n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simpa only [Pn] using h.1
    · have hz : ((n + 1 : ℕ) : K i) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hh
      have e := h.2 (n + 1) (by omega) (by omega); rw [solveIff _ hz] at e
      rw [e, Pn, Nat.cast_succ]; congr 2; apply sum_congr rfl; intro k _
      exact ih k.val k.isLt (by have := k.isLt; omega)

private def obstruction {R : Type*} [Field R] (l : R) (n : ℕ) : M R :=
  resB l * ∑ k : Fin n, Pn l k.val

private lemma obs {R : Type*} [CommRing R] (l : R) (A : M R) :
    resB l * A = !![0, 0; l * A 0 0, l * A 0 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [resB, Matrix.mul_apply, Fin.sum_univ_two]

private def running {R : Type*} [Field R] (l : R) (n : ℕ) : M R :=
  ∑ k : Fin (n + 1), Pn l k.val

private lemma run0 {R : Type*} [Field R] (l : R) : running l 0 = 1 := by
  simp [running, Pn]

private lemma runS {R : Type*} [Field R] (l : R) (n : ℕ) :
    running l (n + 1) = running l n + solve (n + 1 : R) (resB l * running l n) := by
  rw [running, Fin.sum_univ_castSucc]; change running l n + Pn l (n + 1) = _; rw [Pn]; rfl

private def delta {R : Type*} [Field R] [DecidableEq R] (l : R) (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => if Pn l (k + 1) 0 0 = 0 then delta l k else k + 1

private lemma degreeTest {R : Type*} [Field R] [DecidableEq R] (l : R) (n : ℕ) :
    delta l n ≤ n ∧
      Pn l (delta l n) 0 0 ≠ 0 ∧ ∀ j : ℕ, delta l n < j → j ≤ n → Pn l j 0 0 = 0 := by
  induction n with
  | zero =>
    refine ⟨le_rfl, by simp [delta, Pn], ?_⟩; intro j hj hj0; change 0 < j at hj
    omega
  | succ n ih =>
    rw [delta]; split_ifs with e
    · refine ⟨by omega, ih.2.1, ?_⟩; intro j h hj
      rcases Nat.eq_or_lt_of_le hj with rfl | lt
      · exact e
      · exact ih.2.2 _ h (by omega)
    · exact ⟨le_rfl, e, by intro j h hj; omega⟩

private def fast {R : Type*} [Field R] [DecidableEq R] (l : R) : ℕ → R × R × ℕ
  | 0 => (1, 0, 0)
  | n + 1 =>
    let v := fast l n
    let z := (n + 1 : R)⁻¹
    let u := l * v.1
    let a := u * z ^ 2
    (v.1 + a, v.2.1 + l * v.2.1 * z ^ 2 - 2 * u * z ^ 3, if a = 0 then v.2.2 else n + 1)

private lemma entries {R : Type*} [Field R] (k l : R) (a : M R) :
    let q := solve k (resB l * a)
    q 0 0 = (l * a 0 0) * (k⁻¹) ^ 2 ∧
      q 0 1 = l * a 0 1 * (k⁻¹) ^ 2 - 2 * (l * a 0 0) * (k⁻¹) ^ 3 :=
  by simp [solve, obs, adFormula]; constructor <;> ring

private lemma summary (i : I) (l : K i) (n : ℕ) :
    fast l n = (running l n 0 0, running l n 0 1, delta l n) := by
  induction n with
  | zero => simp [fast, run0, delta]
  | succ n ih =>
    have h := entries (n + 1 : K i) l (running l n); rw [fast, ih, runS, delta]
    have e : Pn l (n + 1) = solve (n + 1 : K i) (resB l * running l n) := by rw [Pn]; rfl
    simp only [Matrix.add_apply, e, h.1, h.2]; congr 1; abel

private def roots0 : Array ℕ :=
  #[0, 2, 5, 5, 1]

private def roots1 : Array ℕ :=
  #[0, 7, 7, 2, 7, 3, 1]

private def roots2 : Array ℕ :=
  #[0, 11, 3, 11, 11, 11, 4, 2, 5, 11, 1]

private def roots3 : Array ℕ :=
  #[0, 5, 13, 6, 3, 13, 13, 13, 13, 2, 4, 13, 1]

private def roots4 : Array ℕ :=
  #[0, 4, 7, 17, 8, 17, 17, 17, 3, 5, 17, 17, 17, 2, 17, 6, 1]

private def roots5 : Array ℕ :=
  #[0, 19, 6, 4, 19, 19, 19, 19, 7, 19, 3, 19, 8, 5, 9, 2, 19, 19, 1]

private def roots6 : Array ℕ :=
  #[0, 23, 23, 23, 23, 8, 23, 4, 23, 23, 6, 9, 23, 23, 3, 10, 23, 11, 23, 2, 7, 5, 1]

private def roots7 : Array ℕ :=
  #[0, 12, 29, 29, 5, 13, 9, 14, 29, 7, 29, 29, 29, 4, 29, 29, 10, 29, 29, 29, 3, 29, 6,
    8, 11, 2, 29, 29, 1]

private def roots8 : Array ℕ :=
  #[0, 31, 31, 11, 31, 31, 5, 31, 31, 31, 31, 12, 9, 7, 31, 4, 31, 13, 31, 31, 31, 14, 3,
    15, 10, 31, 6, 2, 31, 8, 1]

private def roots9 : Array ℕ :=
  #[0, 6, 37, 16, 12, 37, 37, 17, 37, 18, 8, 10, 5, 37, 37, 37, 13, 37, 37, 37, 37, 4, 37,
    37, 37, 7, 14, 11, 3, 37, 9, 37, 37, 2, 15, 37, 1]

private def roots10 : Array ℕ :=
  #[0, 9, 11, 41, 18, 6, 41, 41, 19, 14, 20, 41, 41, 41, 41, 41, 5, 41, 8, 41, 12, 15, 41,
    10, 41, 4, 41, 41, 41, 41, 41, 16, 3, 7, 41, 41, 13, 2, 41, 17, 1]

private def roots11 : Array ℕ :=
  #[0, 43, 16, 13, 43, 9, 43, 6, 11, 43, 43, 43, 17, 43, 43, 43, 43, 43, 5, 14, 18, 43, 8,
    43, 43, 43, 19, 4, 12, 10, 20, 43, 21, 15, 3, 43, 43, 7, 43, 2, 43, 43, 1]

private def roots12 : Array ℕ :=
  #[0, 47, 47, 47, 47, 18, 47, 47, 47, 47, 15, 6, 47, 9, 47, 19, 47, 47, 47, 13, 11, 47,
    5, 20, 47, 47, 16, 47, 47, 21, 8, 4, 47, 22, 47, 23, 47, 47, 3, 14, 17, 10, 47, 2, 12,
    7, 1]

private def roots13 : Array ℕ :=
  #[0, 23, 53, 53, 7, 53, 10, 24, 53, 16, 19, 25, 53, 26, 53, 12, 14, 6, 53, 53, 53, 53,
    53, 53, 20, 9, 53, 53, 5, 17, 53, 53, 53, 53, 53, 53, 21, 4, 11, 53, 15, 53, 8, 13, 3,
    53, 22, 18, 53, 2, 53, 53, 1]

private def roots14 : Array ℕ :=
  #[0, 59, 23, 59, 59, 59, 17, 59, 13, 59, 7, 15, 59, 20, 24, 59, 59, 59, 10, 59, 59, 59,
    59, 6, 25, 59, 59, 59, 59, 59, 18, 21, 26, 12, 5, 59, 59, 9, 27, 16, 14, 59, 28, 4,
    29, 59, 59, 22, 59, 59, 3, 59, 19, 59, 8, 2, 11, 59, 1]

private def roots15 : Array ℕ :=
  #[0, 11, 61, 27, 22, 19, 61, 61, 61, 28, 61, 61, 7, 29, 13, 30, 17, 61, 61, 15, 23, 61,
    10, 61, 61, 6, 61, 20, 61, 61, 61, 61, 61, 61, 24, 61, 5, 61, 61, 12, 61, 9, 18, 61,
    61, 4, 25, 21, 14, 16, 61, 61, 3, 61, 61, 61, 26, 2, 8, 61, 1]

private def roots16 : Array ℕ :=
  #[0, 67, 20, 8, 67, 14, 67, 23, 27, 67, 67, 18, 16, 11, 67, 67, 67, 67, 7, 67, 28, 67,
    67, 67, 67, 67, 67, 24, 21, 67, 29, 6, 13, 67, 10, 67, 67, 67, 30, 67, 67, 19, 5, 15,
    31, 25, 17, 67, 32, 67, 33, 4, 22, 9, 67, 67, 67, 12, 3, 67, 67, 26, 67, 2, 67, 67, 1]

private def roots17 : Array ℕ :=
  #[0, 71, 71, 71, 71, 71, 71, 8, 71, 71, 71, 29, 71, 22, 25, 71, 71, 14, 71, 71, 71, 11,
    7, 30, 71, 71, 20, 71, 16, 71, 71, 18, 71, 31, 26, 6, 71, 71, 71, 23, 71, 32, 10, 71,
    13, 71, 5, 33, 71, 71, 71, 34, 27, 35, 71, 4, 21, 71, 71, 15, 71, 9, 3, 24, 71, 19,
    17, 2, 28, 12, 1]

private def roots18 : Array ℕ :=
  #[0, 27, 12, 17, 19, 73, 33, 73, 24, 8, 73, 73, 34, 73, 73, 73, 35, 73, 36, 28, 73, 73,
    73, 14, 7, 11, 73, 22, 73, 73, 73, 73, 25, 73, 73, 29, 16, 6, 20, 73, 73, 18, 73, 73,
    73, 73, 10, 73, 5, 30, 13, 73, 73, 73, 26, 23, 73, 4, 73, 73, 73, 31, 73, 73, 3, 9,
    73, 15, 73, 2, 21, 32, 1]

private def roots19 : Array ℕ :=
  #[0, 79, 79, 32, 79, 79, 28, 25, 79, 79, 79, 79, 15, 79, 12, 8, 79, 33, 79, 79, 79, 79,
    79, 79, 23, 79, 79, 17, 29, 34, 7, 79, 79, 21, 19, 26, 79, 11, 79, 35, 79, 14, 79, 6,
    79, 79, 79, 36, 30, 79, 79, 79, 79, 37, 5, 79, 24, 38, 10, 39, 16, 27, 79, 4, 79, 79,
    31, 79, 13, 22, 3, 18, 79, 79, 20, 2, 79, 9, 1]

private def roots20 : Array ℕ :=
  #[0, 83, 9, 83, 83, 24, 34, 83, 18, 83, 83, 83, 83, 30, 22, 20, 83, 83, 27, 8, 35, 83,
    12, 83, 15, 83, 83, 83, 83, 83, 83, 83, 36, 83, 7, 31, 83, 83, 83, 25, 83, 83, 37, 17,
    83, 11, 28, 6, 83, 83, 38, 83, 23, 14, 19, 32, 39, 21, 5, 83, 40, 83, 41, 83, 83, 83,
    10, 4, 83, 83, 83, 26, 29, 33, 3, 83, 16, 83, 83, 2, 13, 83, 1]

private def roots21 : Array ℕ :=
  #[0, 34, 40, 89, 21, 23, 89, 89, 9, 13, 41, 16, 89, 89, 89, 89, 42, 28, 31, 89, 43, 35,
    44, 89, 89, 8, 89, 89, 89, 89, 89, 89, 18, 89, 12, 89, 26, 89, 89, 36, 7, 89, 15, 89,
    32, 20, 89, 24, 89, 29, 22, 89, 89, 6, 89, 37, 89, 11, 89, 89, 89, 89, 89, 89, 5, 89,
    89, 17, 33, 38, 89, 14, 27, 4, 89, 89, 89, 89, 10, 30, 3, 39, 89, 89, 19, 2, 89, 25,
    1]

private def roots22 : Array ℕ :=
  #[0, 22, 17, 26, 44, 97, 24, 97, 34, 31, 97, 38, 45, 97, 97, 97, 9, 97, 46, 97, 97, 97,
    47, 97, 48, 13, 97, 19, 97, 97, 97, 39, 29, 8, 97, 16, 35, 97, 97, 97, 97, 97, 97, 32,
    21, 97, 97, 27, 7, 40, 12, 97, 97, 23, 25, 97, 97, 97, 97, 97, 97, 6, 36, 97, 18, 41,
    15, 97, 97, 97, 30, 97, 5, 11, 97, 33, 97, 97, 97, 42, 97, 4, 97, 97, 97, 20, 37, 97,
    3, 28, 97, 43, 97, 2, 10, 14, 1]

private def roots23 : Array ℕ :=
  #[0, 10, 101, 101, 20, 46, 14, 101, 101, 30, 101, 101, 101, 47, 17, 101, 40, 36, 101,
    48, 9, 22, 33, 49, 28, 50, 101, 101, 101, 101, 24, 26, 101, 13, 101, 101, 41, 8, 101,
    101, 101, 101, 101, 19, 101, 37, 101, 16, 101, 31, 101, 101, 7, 101, 42, 101, 34, 101,
    12, 101, 101, 101, 101, 101, 21, 6, 101, 101, 29, 101, 43, 38, 101, 101, 101, 101, 5,
    23, 15, 27, 18, 11, 25, 101, 44, 4, 101, 32, 35, 101, 101, 101, 3, 101, 101, 39, 45,
    2, 101, 101, 1]

private def roots24 : Array ℕ :=
  #[0, 103, 103, 10, 103, 43, 32, 103, 103, 103, 14, 35, 20, 103, 103, 103, 103, 103, 103,
    103, 17, 44, 9, 103, 39, 103, 103, 30, 103, 103, 103, 22, 103, 103, 103, 45, 103, 13,
    103, 8, 28, 103, 24, 36, 33, 26, 103, 46, 40, 103, 103, 19, 103, 16, 7, 103, 103, 47,
    103, 103, 103, 103, 12, 103, 103, 48, 103, 6, 103, 31, 41, 49, 103, 37, 21, 50, 103,
    51, 5, 103, 34, 103, 103, 103, 15, 11, 29, 4, 18, 23, 42, 103, 103, 103, 3, 27, 25,
    103, 103, 2, 103, 38, 1]

private def roots25 : Array ℕ :=
  #[0, 107, 31, 107, 107, 40, 23, 10, 45, 107, 107, 107, 107, 107, 107, 29, 107, 25, 14,
    107, 27, 34, 37, 107, 46, 107, 9, 107, 20, 107, 107, 41, 17, 107, 107, 107, 107, 107,
    47, 107, 107, 107, 107, 8, 107, 13, 32, 107, 107, 107, 48, 22, 107, 107, 38, 42, 107,
    107, 7, 35, 49, 107, 107, 30, 107, 16, 24, 19, 50, 107, 12, 6, 28, 26, 51, 107, 107,
    43, 52, 107, 53, 107, 5, 107, 39, 107, 107, 107, 33, 107, 107, 4, 107, 11, 21, 36, 15,
    44, 3, 107, 107, 107, 107, 2, 18, 107, 1]

private def roots26 : Array ℕ :=
  #[0, 33, 109, 18, 43, 39, 109, 50, 109, 10, 109, 109, 36, 109, 109, 51, 23, 109, 109,
    109, 31, 52, 14, 109, 109, 53, 44, 54, 9, 25, 109, 29, 109, 109, 27, 40, 20, 109, 17,
    109, 109, 109, 109, 34, 109, 8, 45, 109, 37, 13, 109, 109, 109, 109, 109, 109, 109,
    109, 109, 109, 7, 22, 109, 41, 46, 109, 32, 109, 109, 109, 109, 16, 109, 6, 12, 19,
    109, 109, 24, 109, 47, 30, 38, 35, 5, 109, 109, 26, 28, 42, 109, 109, 109, 4, 48, 109,
    109, 11, 109, 109, 3, 109, 15, 109, 21, 2, 49, 109, 1]

private def roots27 : Array ℕ :=
  #[0, 15, 26, 113, 30, 113, 113, 28, 52, 45, 113, 21, 113, 10, 41, 18, 53, 113, 35, 113,
    113, 113, 54, 113, 113, 38, 55, 113, 56, 113, 14, 46, 9, 113, 113, 113, 23, 113, 113,
    113, 113, 33, 113, 113, 42, 113, 113, 113, 113, 8, 17, 47, 20, 25, 113, 113, 31, 13,
    113, 113, 36, 39, 27, 29, 7, 113, 113, 113, 113, 48, 113, 113, 43, 113, 113, 113, 113,
    6, 113, 113, 113, 22, 12, 16, 113, 49, 113, 34, 5, 113, 113, 19, 113, 113, 113, 40,
    113, 4, 44, 50, 37, 113, 24, 113, 3, 11, 32, 113, 113, 2, 113, 51, 1]

private def roots28 : Array ℕ :=
  #[0, 127, 127, 39, 127, 54, 11, 45, 127, 127, 25, 127, 49, 127, 42, 127, 127, 127, 127,
    127, 19, 127, 127, 55, 22, 127, 127, 10, 37, 15, 127, 127, 127, 27, 127, 127, 127,
    127, 127, 56, 50, 127, 127, 46, 127, 35, 9, 127, 29, 127, 127, 40, 127, 57, 33, 31,
    43, 18, 14, 24, 127, 127, 127, 8, 127, 58, 51, 21, 127, 127, 127, 127, 127, 127, 127,
    59, 127, 47, 7, 127, 38, 127, 127, 60, 127, 13, 26, 127, 127, 61, 52, 6, 17, 62, 127,
    63, 44, 41, 127, 127, 127, 36, 5, 127, 127, 28, 23, 127, 20, 48, 12, 4, 53, 127, 34,
    127, 30, 127, 3, 32, 127, 127, 127, 2, 127, 16, 1]

private def root (i : I) (l : K i) : ℕ :=
  ((#[roots0, roots1, roots2, roots3, roots4, roots5, roots6, roots7, roots8, roots9,
            roots10, roots11, roots12, roots13, roots14, roots15, roots16, roots17,
            roots18, roots19, roots20, roots21, roots22, roots23, roots24, roots25,
            roots26, roots27, roots28]).getD
        i.val #[]).getD
    l.val (p i)

private def good (i : I) (l : K i) : Prop :=
  root i l < p i

private instance instResidueGood (i : I) (l : K i) : Decidable (good i l) := by
  unfold good; infer_instance

private def test (i : I) (l : K i) : Prop :=
  let v := fast l (p i - 1)
  let r := root i l
  (∀ j : Fin (p i), ((j.val : K i) ^ 2 = -l) → r ≤ j.val) ∧
    (good i l → (r : K i) ^ 2 = -l) ∧
      (l * v.1 = (if good i l then 0 else 4 * l) ∧
        l * v.2.1 = 0 ∧ v.2.2 = if good i l then r else p i - 1)

private instance instGaugeProfile (i : I) (l : K i) : Decidable (test i l) := by
  unfold test; infer_instance

private lemma c0 : ∀ l : K 0, test 0 l := by decide +kernel

private lemma c1 : ∀ l : K 1, test 1 l := by decide +kernel

private lemma c2 : ∀ l : K 2, test 2 l := by decide +kernel

private lemma c3 : ∀ l : K 3, test 3 l := by decide +kernel

private lemma c4 : ∀ l : K 4, test 4 l := by decide +kernel

private lemma c5 : ∀ l : K 5, test 5 l := by decide +kernel

private lemma c6 : ∀ l : K 6, test 6 l := by decide +kernel

private lemma c7 : ∀ l : K 7, test 7 l := by decide +kernel

private lemma c8 : ∀ l : K 8, test 8 l := by decide +kernel

private lemma c9 : ∀ l : K 9, test 9 l := by decide +kernel

private lemma c10 : ∀ l : K 10, test 10 l := by decide +kernel

private lemma c11 : ∀ l : K 11, test 11 l := by decide +kernel

private lemma c12 : ∀ l : K 12, test 12 l := by decide +kernel

private lemma c13 : ∀ l : K 13, test 13 l := by decide +kernel

private lemma c14 : ∀ l : K 14, test 14 l := by decide +kernel

private lemma c15 : ∀ l : K 15, test 15 l := by decide +kernel

private lemma c16 : ∀ l : K 16, test 16 l := by decide +kernel

private lemma c17 : ∀ l : K 17, test 17 l := by decide +kernel

private lemma c18 : ∀ l : K 18, test 18 l := by decide +kernel

private lemma c19 : ∀ l : K 19, test 19 l := by decide +kernel

private lemma c20 : ∀ l : K 20, test 20 l := by decide +kernel

private lemma c21 : ∀ l : K 21, test 21 l := by decide +kernel

private lemma c22 : ∀ l : K 22, test 22 l := by decide +kernel

private lemma c23 : ∀ l : K 23, test 23 l := by decide +kernel

private lemma c24 : ∀ l : K 24, test 24 l := by decide +kernel

private lemma c25 : ∀ l : K 25, test 25 l := by decide +kernel

private lemma c26 : ∀ l : K 26, test 26 l := by decide +kernel

private lemma c27 : ∀ l : K 27, test 27 l := by decide +kernel

private lemma c28 : ∀ l : K 28, test 28 l := by decide +kernel

private lemma cert (i : I) : ∀ l : K i, test i l := by
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28

private lemma squareIff (i : I) (l : K i) : good i l ↔ ∃ x : K i, x ^ 2 = -l := by
  have c := cert i l; constructor
  · intro h; exact ⟨_, c.2.1 h⟩
  · rintro ⟨x, h⟩
    have b := c.1 ⟨x.val, x.val_lt⟩ (by simpa only [ZMod.natCast_zmod_val] using h)
    exact b.trans_lt x.val_lt

private lemma last (i : I) (l : K i) :
    let S := obstruction l (p i)
    S = !![0, 0; if good i l then 0 else 4 * l, 0] ∧
      delta l (p i - 1) = (if good i l then root i l else p i - 1) := by
  have c := (cert i l).2.2
  change
    l * (fast l (p i - 1)).1 = _ ∧
      l * (fast l (p i - 1)).2.1 = 0 ∧ (fast l (p i - 1)).2.2 = _ at c
  rw [summary] at c; obtain ⟨a, b, d⟩ := c; refine ⟨?_, d⟩
  have e : p i - 1 + 1 = p i := Nat.sub_add_cancel (prime i).one_lt.le
  have h : (∑ j : Fin (p i), Pn l j.val) = running l (p i - 1) := by
    unfold running
    exact congrArg (fun n : ℕ => ∑ j : Fin n, Pn l j.val) e.symm
  change resB l * (∑ j : Fin (p i), Pn l j.val) = _; rw [h, obs]
  exact congrArg₂ (fun x y : K i => !![0, 0; x, y]) a b

private lemma admiss (i : I) (l : K i) (v : M (K i)) :
    (∃ a : ℕ → M (K i), agrees l (p i) a ∧ a (p i) = v) ↔
      adA v + obstruction l (p i) = 0 := by
  constructor
  · rintro ⟨a, h, rfl⟩
    have low : agrees l (p i - 1) a := ⟨h.1, fun j h1 h2 => h.2 j h1 (by omega)⟩
    have e := h.2 (p i) (prime i).pos le_rfl; rw [ZMod.natCast_self, zero_smul] at e
    unfold obstruction
    have u : (∑ j : Fin (p i), Pn l j.val) = ∑ j : Fin (p i), a j.val := by
      apply sum_congr rfl; intro j _; exact (uniqueLow i l a low j.val j.isLt).symm
    rw [u]; exact e.symm
  · intro h; let a (n : ℕ) : M (K i) := if n = p i then v else Pn l n
    refine ⟨a, ⟨by simp [a, Ne.symm (prime i).ne_zero, Pn], ?_⟩, by simp [a]⟩
    intro j hpos hle
    have es : (∑ k : Fin j, a k.val) = ∑ k : Fin j, Pn l k.val := by
      apply sum_congr rfl
      intro k _; exact ite_eq_right (Nat.ne_of_lt (k.isLt.trans_le hle))
    rw [es]; rcases Nat.eq_or_lt_of_le hle with rfl | lt
    · simp only [a, ite_true, ZMod.natCast_self, zero_smul]; exact h.symm
    · rw [show a j = Pn l j from ite_eq_right lt.ne]; exact coeff i l hpos lt

private def liftShape {R : Type*} [Semiring R] (a : R × R) : M R :=
  !![a.1, a.2; 0, a.1]

private def lifts (i : I) (l : K i) : Finset (M (K i)) :=
  if good i l then univ.image liftShape else ∅

private lemma nd (i : I) : (4 : K i) ≠ 0 := by
  have h : ∀ i : I, (4 : K i) ≠ 0 := by decide +kernel
  exact h i

private lemma liftsProp (i : I) (l : K i) (v : M (K i)) :
    v ∈ lifts i l ↔ ∃ a : ℕ → M (K i), agrees l (p i) a ∧ a (p i) = v := by
  rw [admiss, (last i l).1, adFormula]; by_cases h : good i l
  · simp only [lifts, h, ↓reduceIte, mem_image, mem_univ, true_and]; constructor
    · rintro ⟨⟨a, b⟩, rfl⟩; ext j k; fin_cases j <;> fin_cases k <;> simp [liftShape]
    · intro eq; have h0 := congrFun (congrFun eq 0) 0
      have h1 := congrFun (congrFun eq 0) 1; change v 1 0 + 0 = 0 at h0
      change (v 1 1 - v 0 0) + 0 = 0 at h1; rw [add_zero] at h0
      rw [add_zero, sub_eq_zero] at h1; refine ⟨(v 0 0, v 0 1), ?_⟩; ext j k
      fin_cases j <;> fin_cases k <;> simp [liftShape, h0, h1]
  · have ne : l ≠ 0 := by intro e; apply h; rw [squareIff, e]; exact ⟨0, by simp⟩
    simp only [lifts, ite_eq_right h, notMem_empty, false_iff]; intro e
    have eq := congrFun (congrFun e 1) 0; change 0 + 4 * l = 0 at eq
    exact mul_ne_zero (nd i) ne (by simpa only [zero_add] using eq)

private lemma liftsCard (i : I) (l : K i) :
    (lifts i l).card = (if good i l then p i ^ 2 else 0) := by
  by_cases h : good i l
  · have hi : Function.Injective (liftShape (R := K i)) := by
      intro a b e
      exact Prod.ext (congrFun (congrFun e 0) 0) (congrFun (congrFun e 0) 1)
    simp only [lifts, h, ↓reduceIte, card_image_of_injective _ hi, card_univ,
      Fintype.card_prod, ZMod.card, pow_two]
  · simp [lifts, h]

private def primes : Finset ℕ :=
  univ.image p

private lemma rangeP : ∀ q : Fin 128, 5 ≤ q.val → q.val.Prime → q.val ∈ primes := by
  decide +kernel

private lemma total :
    (∑ i : I, p i) = 1715 ∧
      (∑ i : I, (univ.filter (good i)).card) = 872 ∧
        Function.Injective p ∧ ∀ i : I, 5 ≤ p i ∧ p i < 128 :=
  by decide +kernel

private lemma oneField (i : I) (l : K i) :
    let q := p i
    let Z := lifts i l
    let S := obstruction l q
    let deg := delta l (q - 1)
    agrees l (q - 1) (Pn l) ∧
      (∀ a : ℕ → M (K i), agrees l (q - 1) a → ∀ j < q, a j = Pn l j) ∧
        (∀ v, v ∈ Z ↔ ∃ a : ℕ → M (K i), agrees l q a ∧ a q = v) ∧
          Z.card = (if ∃ x : K i, x ^ 2 = -l then q ^ 2 else 0) ∧
            Matrix.trace S = 0 ∧
              S 1 0 = (if ∃ x : K i, x ^ 2 = -l then 0 else 4 * l) ∧
                deg < q ∧
                  Pn l deg 0 0 ≠ 0 ∧
                    (∀ j : ℕ, deg < j → j < q → Pn l j 0 0 = 0) ∧
                      (if ∃ x : K i, x ^ 2 = -l then
                        (deg : K i) ^ 2 = -l ∧
                          ∀ k : Fin q, (k.val : K i) ^ 2 = -l → deg ≤ k.val
                      else deg = q - 1) := by
  dsimp only; simp only [← squareIff i l]; have e := last i l
  have d := degreeTest l (p i - 1); have pos : 0 < p i := (prime i).pos
  refine
    ⟨⟨by rw [Pn], fun j h u => coeff i l h (by omega)⟩, ?_, liftsProp i l, liftsCard i l,
      ?_, ?_, by omega, d.2.1, fun j h u => d.2.2 j h (by omega), ?_⟩
  · intro a h j u; exact uniqueLow i l a h j u
  · rw [e.1, Matrix.trace_fin_two]; simp
  · rw [e.1]; rfl
  · rw [e.2]; by_cases h : good i l
    · simp only [ite_eq_left h]; exact ⟨(cert i l).2.1 h, (cert i l).1⟩
    · simp only [ite_eq_right h]

/-- **A first modular resonance for a normalized gauge.**
For every prime $5\le p<128$ take $\lambda\in\mathbf F_p$ and residues
$A=\begin{pmatrix}0&1\\0&0\end{pmatrix}$,
$B=\begin{pmatrix}0&0\\\lambda&0\end{pmatrix}$. Seek $P(0)=I$ satisfying
$tP'=AP-PA+tBP/(1-t)$. The coefficients through degree $p-1$ are unique.
They extend through degree $p$ exactly when $-\lambda$ is a square, including
zero, in which case there are $p^2$ choices of the new coefficient. Precisely
872 of the 1,715 parameters across the 29 fields admit the extension.

Indeed $S=B\sum_{j=0}^{p-1}P_j$ must equal $-[A,P_p]$. Its trace is zero;
its lower left entry is zero in the square case and $4\lambda$ otherwise.
The upper left entry of the truncation has degree equal to the least residue
$d$ satisfying $d^2=-\lambda$ when one exists, and degree $p-1$ otherwise.
No assertion is made about extending a solution to every order.

Source: Richard Hain,
[Lectures on the Hodge-de Rham Theory of the Fundamental Group of the Thrice-Punctured Projective Line](https://swc-math.github.io/aws/2005/05HainNotes.pdf#page=39),
§4.3, Lemma 24, pp. 39–41. The normalized regular-singular gauge is the input.
The finite-field residues and obstruction are derived here. -/
public theorem first_resonance_of_a_nilpotent_residue_gauge_over_small_prime_fields :
    ∃ u : Fin 29 → ℕ,
      let p (i : Fin 29) := u i + 1
      Function.Injective p ∧
        (∀ i, 5 ≤ p i ∧ p i < 128 ∧ (p i).Prime) ∧
          (∀ q : ℕ, 5 ≤ q → q < 128 → q.Prime → ∃ i, p i = q) ∧
            (∑ i, p i) = 1715 ∧
              (∑ i : Fin 29,
                    (univ.filter
                        (fun l : ZMod (p i) => ∃ x : ZMod (p i), x ^ 2 = -l)).card) =
                  872 ∧
                ∀ (i : Fin 29) (l : ZMod (p i)),
                  let q := p i
                  let K := ZMod q
                  let M := Matrix (Fin 2) (Fin 2) K
                  let A : M := !![0, 1; 0, 0]
                  let B : M := !![0, 0; l, 0]
                  let solves (n : ℕ) (a : ℕ → M) : Prop :=
                    a 0 = 1 ∧
                      ∀ j : ℕ,
                        0 < j →
                          j ≤ n →
                            (j : K) • a j = A * a j - a j * A + B * ∑ k : Fin j, a k.val
                  ∃ (P : ℕ → M) (Z : Finset M) (d : ℕ),
                    let S : M := B * ∑ j : Fin q, P j.val
                    solves (q - 1) P ∧
                      (∀ a, solves (q - 1) a → ∀ j < q, a j = P j) ∧
                        (∀ v, v ∈ Z ↔ ∃ a, solves q a ∧ a q = v) ∧
                          Z.card = (if ∃ x : K, x ^ 2 = -l then q ^ 2 else 0) ∧
                            Matrix.trace S = 0 ∧
                              S 1 0 = (if ∃ x : K, x ^ 2 = -l then 0 else 4 * l) ∧
                                d < q ∧
                                  P d 0 0 ≠ 0 ∧
                                    (∀ j : ℕ, d < j → j < q → P j 0 0 = 0) ∧
                                      (if ∃ x : K, x ^ 2 = -l then
                                        (d : K) ^ 2 = -l ∧
                                          ∀ k : Fin q, (k.val : K) ^ 2 = -l → d ≤ k.val
                                      else d = q - 1) := by
  refine
    ⟨minusOne, total.2.2.1, fun i => ⟨(total.2.2.2 i).1, (total.2.2.2 i).2, prime i⟩, ?_,
      total.1, ?_, ?_⟩
  · intro q lo hi hp; obtain ⟨i, _, eq⟩ := mem_image.mp (rangeP ⟨q, hi⟩ lo hp)
    exact ⟨i, eq⟩
  · change (∑ i : I, (univ.filter (fun l : K i => ∃ x : K i, x ^ 2 = -l)).card) = 872
    simpa only [squareIff] using total.2.1
  · intro i l; change K i at l; let t : ℕ → M (K i) := Pn l
    exact ⟨t, lifts i l, delta (R := K i) l (p i - 1), oneField i l⟩


end SmallPrimeGaugeResonance
