/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib

/-! # The reconstruction lattice for seven decimal digits -/
namespace MetaMathlibExt
namespace SevenDigitLattice
private abbrev coord (i j : ℤ) : ℤ × ℤ :=
  (70 * i + 13973 * j, -710 * i + 1131 * j)

private abbrev qf (i j : ℤ) :=
  509000 * i ^ 2 + 350200 * i * j + 196523890 * j ^ 2

private lemma form (i j : ℤ) : (coord i j).1 ^ 2 + (coord i j).2 ^ 2 = qf i j := by
  dsimp [coord, qf]; ring

private lemma basis (r t : ℤ) :
    10000000 ∣ r - 7197183 * t ↔ ∃! c : ℤ × ℤ, coord c.1 c.2 = (r, t) := by
  constructor
  · rintro ⟨k, K⟩; let i := 814 * t + 1131 * k; let j := 511 * t + 710 * k;
    refine ⟨(i, j), ?_, ?_⟩
    · apply Prod.ext <;> dsimp [coord, i, j] <;> omega
    · rintro ⟨a, b⟩ E; have A := congrArg Prod.fst E; have B := congrArg Prod.snd E;
      apply Prod.ext <;> dsimp [coord, i, j] at * <;> omega
  · rintro ⟨⟨i, j⟩, H, _⟩; have A := congrArg Prod.fst H; have B := congrArg Prod.snd H;
    dsimp [coord] at A B; use 511 * i - 814 * j; omega

private lemma consecutive (i : ℤ) : 0 ≤ i * (i - 1) ∧ 0 ≤ i * (i + 1) := by
  rcases le_or_gt i (-1) with h | h
  · exact
      ⟨mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega),
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)⟩
  by_cases z : i = 0; · simp [z]
  exact ⟨mul_nonneg (by omega) (by omega), mul_nonneg (by omega) (by omega)⟩

private lemma short (i j : ℤ) :
    qf i j ≤ 196523890 ↔ (j = 0 ∧ -19 ≤ i ∧ i ≤ 19) ∨ (i = 0 ∧ (j = 1 ∨ j = -1)) := by
  constructor
  · intro h; unfold qf at h;
    have hj : j ^ 2 < 2 := by nlinarith only [h, sq_nonneg (509000 * i + 175100 * j)]
    have J : -1 ≤ j ∧ j ≤ 1 := by
      constructor <;> by_contra! N <;>
        first
        |
          nlinarith only [hj,
            mul_nonneg (show 0 ≤ -j - 2 by omega) (show 0 ≤ -j + 2 by omega)]
        | nlinarith only [hj, mul_nonneg (show 0 ≤ j - 2 by omega) (show 0 ≤ j + 2 by omega)]
    rcases J with ⟨a, b⟩; interval_cases j
    · right; refine ⟨?_, Or.inr rfl⟩; rcases consecutive i with ⟨A, B⟩; by_contra! N;
      rcases lt_or_gt_of_ne N with l | l <;> nlinarith only [A, B, h, l]
    · left;
      refine ⟨rfl, ?_, ?_⟩ <;> by_contra! N <;>
        first
        |
          nlinarith only [h,
            mul_nonneg (show 0 ≤ -i - 20 by omega) (show 0 ≤ -i + 20 by omega)]
        | nlinarith only [h, mul_nonneg (show 0 ≤ i - 20 by omega) (show 0 ≤ i + 20 by omega)]
    · right; refine ⟨?_, Or.inl rfl⟩; rcases consecutive i with ⟨A, B⟩; by_contra! N;
      rcases lt_or_gt_of_ne N with l | l <;> nlinarith only [A, B, h, l]
  · rintro (⟨rfl, L, H⟩ | ⟨rfl, rfl | rfl⟩);
    · dsimp [qf]; nlinarith [mul_nonneg (show 0 ≤ 19 - i by omega) (show 0 ≤ 19 + i by omega)]
    all_goals decide

private lemma fractions (a d : ℕ) (D : 0 < d) (B : d ≤ 15909) (C : a.Coprime d) :
    (7197183 * d ≤ 10000000 * a ∧ 10000000 * a < 7197184 * d) ↔
      (a = 511 ∧ d = 710) ∨ (a = 11450 ∧ d = 15909) := by
  constructor
  · rintro ⟨L, H⟩; let k : ℤ := 421 * (a : ℤ) - 303 * (d : ℤ);
    let m : ℤ := 710 * (a : ℤ) - 511 * (d : ℤ);
    have A : (a : ℤ) = 511 * k - 303 * m := by dsimp [k, m]; ring
    have E : (d : ℤ) = 710 * k - 421 * m := by dsimp [k, m]; ring
    have I : m = 0 ∨ m = 1 := by dsimp [m]; omega
    rcases I with Z | Z
    · left; let z := k.toNat; have K : (z : ℤ) = k := by dsimp [z]; omega
      have V : a = 511 * z := by omega
      have W : d = 710 * z := by omega
      have G : z ∣ 1 := C.gcd_eq_one ▸ Nat.dvd_gcd (V ▸ dvd_mul_left ..) (W ▸ dvd_mul_left ..)
      have := Nat.dvd_one.mp G; omega
    · right; dsimp [m] at Z; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

end SevenDigitLattice
open SevenDigitLattice

/-- **The sharp denominator and successive minima for seven decimal digits.**

Take the lattice of integer pairs $(r,t)$ with $r\equiv7197183t\pmod{10^7}$.
It has basis $(70,-710),(13973,1131)$ of determinant $10^7$. Its squared successive
minima are 509000 and 196523890. The nonzero vectors up to the second length are
the first nineteen positive and negative multiples of the first basis vector and
both signs of the second. For a reduced nonnegative fraction with positive denominator
at most 15909, the seven-digit prefix 7197183 occurs only for $511/710$ and $11450/15909$.

Source: Victor Shoup, [A Computational Introduction to Number Theory and Algebra](https://shoup.net/ntb/ntb-v2.pdf#page=112),
second edition, §4.6.1, Example 4.5 and Fig. 4.1, pp. 94–95. The example recovers
the fraction with denominator at most 1000. The lattice minima and the first
competing denominator are derived here. -/
public theorem sharp_denominator_and_successive_minima_for_seven_decimal_digits :
    let c (i j : ℤ) : ℤ × ℤ := (70 * i + 13973 * j, -710 * i + 1131 * j)
    (∀ r t : ℤ, 10000000 ∣ r - 7197183 * t ↔ ∃! v : ℤ × ℤ, c v.1 v.2 = (r, t)) ∧
      (70 * 1131 - (-710) * 13973 : ℤ) = 10000000 ∧
        (∀ i j : ℤ,
            (c i j).1 ^ 2 + (c i j).2 ^ 2 =
              509000 * i ^ 2 + 2 * 175100 * i * j + 196523890 * j ^ 2) ∧
          (∀ i j : ℤ,
              (c i j).1 ^ 2 + (c i j).2 ^ 2 ≤ 196523890 ↔
                (j = 0 ∧ -19 ≤ i ∧ i ≤ 19) ∨ (i = 0 ∧ (j = 1 ∨ j = -1))) ∧
            (∀ i j : ℤ, (i, j) ≠ (0, 0) → 509000 ≤ (c i j).1 ^ 2 + (c i j).2 ^ 2) ∧
              (∀ i j : ℤ, j ≠ 0 → 196523890 ≤ (c i j).1 ^ 2 + (c i j).2 ^ 2) ∧
                ∀ a d : ℕ,
                  0 < d →
                    d ≤ 15909 →
                      a.Coprime d →
                        (7197183 * d ≤ 10000000 * a ∧ 10000000 * a < 7197184 * d ↔
                          (a = 511 ∧ d = 710) ∨ (a = 11450 ∧ d = 15909)) := by
  intro c;
  refine ⟨basis, by decide, form, fun i j ↦ by rw [form]; exact short i j, ?_, ?_, fractions⟩
  · intro i j h; rw [show (c i j).1 ^ 2 + (c i j).2 ^ 2 = qf i j from form i j]; by_contra! N;
    have H := (short i j).mp (by omega); rcases H with ⟨rfl, _, _⟩ | ⟨rfl, rfl | rfl⟩
    · have I : i ≠ 0 := fun e ↦ h (by rw [e]); dsimp [qf] at N;
      nlinarith [sq_pos_of_ne_zero I]
    all_goals norm_num [qf] at N
  · intro i j h; rw [show (c i j).1 ^ 2 + (c i j).2 ^ 2 = qf i j from form i j]; by_contra! N;
    rcases (short i j).mp (by omega) with ⟨Z, _, _⟩ | ⟨rfl, rfl | rfl⟩; · exact h Z
    all_goals norm_num [qf] at N

end MetaMathlibExt
