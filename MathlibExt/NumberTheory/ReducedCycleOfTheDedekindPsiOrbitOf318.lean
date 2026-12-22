/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.DedekindPsi
public import Mathlib.Data.Nat.PadicValNat
import Mathlib

/-! # The Dedekind psi iteration from 318 -/
namespace MetaMathlibExt
namespace PsiCycle
open ArithmeticFunction
private def step (n : ℕ) :=
  dedekindPsi n - n

private def x (j : ℕ) :=
  step^[j] 318

private def core (n : ℕ) :=
  (n.divMaxPow 3).divMaxPow 2

private lemma succX (j : ℕ) : x (j + 1) = step (x j) :=
  Function.iterate_succ_apply' ..

private lemma scaleOne {p n : ℕ} (P : p.Prime) (D : p ∣ n) (k : ℕ) :
    step (p ^ k * n) = p ^ k * step n := by
  rcases eq_or_ne n 0 with rfl | N
  · simp [step]
  by_cases K : k = 0
  · simp [K]
  have Z := pow_ne_zero k P.ne_zero
  have F : (p ^ k * n).primeFactors = n.primeFactors := by
    rw [Nat.primeFactors_mul Z N, Nat.primeFactors_pow _ K, P.primeFactors]
    exact
      Finset.union_eq_right.mpr
        (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨P, D, N⟩))
  have E := dedekindPsi_eq_rational_prod (mul_ne_zero Z N)
  rw [F, Nat.cast_mul, mul_assoc, ← dedekindPsi_eq_rational_prod N, ← Nat.cast_mul] at E
  unfold step; rw [(Nat.cast_injective (R := ℚ)) E, Nat.mul_sub]

private lemma scale {n : ℕ} (H : 6 ∣ n) (a b : ℕ) :
    step (2 ^ a * 3 ^ b * n) = 2 ^ a * 3 ^ b * step n := by
  have D : 2 ∣ 3 ^ b * n := dvd_mul_of_dvd_right ((by decide : 2 ∣ 6).trans H) _
  rw [mul_assoc, scaleOne Nat.prime_two D,
    scaleOne Nat.prime_three ((by decide : 3 ∣ 6).trans H), mul_assoc]

private def tab : Fin 32 → ℕ :=
  ![318, 330, 534, 546, 798, 1122, 1470, 2562, 3390, 4818, 5838, 7602, 9870, 17778, 17790,
    24978, 27438, 30882, 30894, 34386, 40782, 52530, 82254, 82266, 82278, 106074, 111654,
    111690, 176022, 266346, 266382, 266490]

private lemma cert (j : Fin 31) : step (tab j.castSucc) = tab j.succ := by
  have N : tab j.castSucc ≠ 0 := (by decide +kernel : ∀ i : Fin 31, tab i.castSucc ≠ 0) j
  have H := dedekindPsi_mul_prod_primeFactors N
  have K :=
    (by decide +kernel :
        ∀ i : Fin 31,
          (tab i.succ + tab i.castSucc) * ∏ p ∈ (tab i.castSucc).primeFactors, p =
            tab i.castSucc * ∏ p ∈ (tab i.castSucc).primeFactors, (p + 1))
      j
  have T :=
    Finset.prod_ne_zero_iff.mpr
      (fun p (h : p ∈ (tab j.castSucc).primeFactors) ↦
        (Nat.prime_of_mem_primeFactors h).ne_zero)
  have E := mul_right_cancel₀ T (H.trans K.symm); unfold step; omega

private lemma initial (i : Fin 32) : x i = tab i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (succX _).trans ((congrArg step ih).trans (cert i))

private lemma early (i : ℕ) (I : i < 31) : x i < x (i + 1) ∧ 6 ∣ x i := by
  have E :=
    (by decide +kernel : ∀ j : Fin 31, tab j.castSucc < tab j.succ ∧ 6 ∣ tab j.castSucc)
      ⟨i, I⟩
  rw [← initial, ← initial] at E; exact E

private lemma jumps (i : ℕ) : 6 ∣ x i ∧ (31 ≤ i → x i = 27 * x (i - 19)) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases small : i < 31
    · exact ⟨(early _ small).2, by omega⟩
    have H : x i = 27 * x (i - 19) := by
      by_cases b : i = 31
      · subst i;
        exact
          (initial 31).trans
            (by rw [show 31 - 19 = 12 by decide, show x 12 = tab 12 from initial 12]; decide)
      have L : i = i - 1 + 1 := by omega
      have R : i - 19 = i - 1 - 19 + 1 := by omega
      have T := (ih (i - 1) (by omega)).2 (by omega)
      calc
        x i = step (x (i - 1)) := L ▸ succX _
        _ = step (27 * x (i - 1 - 19)) := congrArg step T
        _ = 27 * step (x (i - 1 - 19)) :=
          scaleOne Nat.prime_three ((by decide : 3 ∣ 6).trans (ih (i - 1 - 19) (by omega)).1)
            3
        _ = 27 * x (i - 19) := by rw [R, succX]
    exact ⟨H ▸ dvd_mul_of_dvd_right (ih (i - 19) (by omega)).1 27, fun _ ↦ H⟩

private lemma inc (i : ℕ) : x i < x (i + 1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < 31
    · exact (early i h).1
    rw [(jumps i).2 (by omega), (jumps (i + 1)).2 (by omega),
      show i + 1 - 19 = i - 19 + 1 by omega]
    exact Nat.mul_lt_mul_of_pos_left (ih _ (by omega)) (by decide)

private lemma block (k r : ℕ) : x (12 + 19 * k + r) = 27 ^ k * x (12 + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(jumps _).2 (by omega : 31 ≤ 12 + 19 * (k + 1) + r),
      show 12 + 19 * (k + 1) + r - 19 = 12 + 19 * k + r by omega, ih, pow_succ'];
    ring

private def rep (i : ℕ) :=
  if i < 12 then i else 12 + (i - 12) % 19

private lemma reprCore (i : ℕ) : core (x i) = core (x (rep i)) := by
  by_cases H : i < 12
  · simp [rep, H]
  have E : i = 12 + 19 * ((i - 12) / 19) + (i - 12) % 19 := by omega
  conv_lhs => rw [E, block]
  unfold core;
  rw [show 27 ^ ((i - 12) / 19) = 3 ^ (3 * ((i - 12) / 19)) by rw [pow_mul]; rfl,
    Nat.divMaxPow_base_pow_mul (by decide : 3 ≠ 0)];
  simp [rep, H]

private lemma distinguish (i j : Fin 31) (H : core (x i) = core (x j)) : i = j := by
  have T :=
    (by decide +kernel :
        ∀ a b : Fin 31, core (tab a.castSucc) = core (tab b.castSucc) → a = b)
      i j
  apply T; rw [← initial, ← initial]; exact H

private lemma coreEq (i j : ℕ) : core (x i) = core (x j) ↔ rep i = rep j := by
  rw [reprCore i, reprCore j]; constructor
  · intro h; have L (n : ℕ) : rep n < 31 := by unfold rep; split <;> omega
    exact congrArg Fin.val (distinguish ⟨_, L i⟩ ⟨_, L j⟩ h)
  · intro h; rw [h]

end PsiCycle
open PsiCycle ArithmeticFunction

/-- **The reduced nineteen-step cycle of the Dedekind psi orbit of 318.**

Start with 318 and replace a term $n$ by $\psi(n)-n$. The terms are strictly increasing
positive multiples of six. The term at index 12 is 9870; nineteen steps later it is
266490. Every subsequent block is the preceding block multiplied by 27.
After removing all powers of two and three, the first twelve terms are transient and
the following nineteen terms repeat. No two different places in those first 31 terms
have the same reduced value. Thus neither the preperiod nor the period can be shortened.

Source: Paul Pollack, [Not Always Buried Deep](https://www.pollack-math.net/NABDofficial.pdf#page=284),
Chapter 8, Exercise 18, p. 271. Unboundedness is posed as an exercise there, with 318
as a suggested starting value. The exact scaling law and the least period are derived here. -/
public theorem reduced_cycle_of_the_dedekind_psi_orbit_of_318 :
    let T := fun n : ℕ ↦ dedekindPsi n - n
    let a := fun j : ℕ ↦ T^[j] 318
    let c := fun j : ℕ ↦ ((a j).divMaxPow 3).divMaxPow 2
    let u := fun j : ℕ ↦ if j < 12 then j else 12 + (j - 12) % 19
    (∀ n a b : ℕ, 6 ∣ n → T (2 ^ a * 3 ^ b * n) = 2 ^ a * 3 ^ b * T n) ∧
      a 12 = 9870 ∧
        a 31 = 266490 ∧
          c 12 = 1645 ∧
            StrictMono a ∧
              (∀ j, 0 < a j ∧ 6 ∣ a j) ∧
                (∀ k r, r < 19 → a (12 + 19 * k + r) = 27 ^ k * a (12 + r)) ∧
                  (∀ i j, c i = c j ↔ u i = u j) ∧ ∀ N : ℕ, ∃ j, N < a j := by
  intro T a c u
  have S := strictMono_nat_of_lt_succ inc
  refine
    ⟨fun _ a b h ↦ scale h a b, initial 12, initial 31, ?_, S, ?_, fun k r _ ↦ block k r,
      coreEq, ?_⟩
  · change core (x 12) = _; rw [show x 12 = tab 12 from initial 12]; decide +kernel
  · intro j;
    exact ⟨lt_of_lt_of_le (by decide : 0 < x 0) (S.monotone (Nat.zero_le _)), (jumps j).1⟩
  · intro N; exact ⟨N + 1, lt_of_lt_of_le (Nat.lt_succ_self _) (S.id_le _)⟩

end MetaMathlibExt
