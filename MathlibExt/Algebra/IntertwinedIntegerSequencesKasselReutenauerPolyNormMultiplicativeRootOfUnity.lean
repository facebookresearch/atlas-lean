/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Basic


/-!
# Multiplicativity of Kassel–Reutenauer polynomials at small roots of unity

For positive coprime inputs, the norms of the Kassel–Reutenauer polynomials evaluated at
`q + q⁻¹` are multiplicative when `q` is a primitive root of order 1, 2, 3 or 4. The proof
uses the odd-divisor formula at 2, -2, -1 and 0, and quadratic characters modulo 3, 4 and 8.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 2.2
(arXiv:2507.15780).
-/

open Polynomial
namespace MetaMathlibExt

private theorem partial_sum_two (r : ℕ) :
    (chebyshevCPartialSum r).eval (2 : ℤ) = 2 * (r : ℤ) + 1 := by
  simp [chebyshevCPartialSum, eval_finsetSum, Chebyshev.C_eval_two, Nat.card_Icc]
  ring

private theorem odd_sum_product (m n : ℕ) (hmn : m.Coprime n) (f : ℕ → ℤ) :
    ∑ d ∈ (m * n).divisors.filter Odd, f d =
      ∑ a ∈ m.divisors.filter Odd, ∑ b ∈ n.divisors.filter Odd, f (a * b) := by
  classical
  simp only [Finset.sum_filter, hmn.divisors_mul, Finset.sum_map]
  change (∑ p ∈ (m.divisors ×ˢ n.divisors).attach,
    if Odd (p.val.1 * p.val.2) then f (p.val.1 * p.val.2) else 0) = _
  rw [Finset.sum_attach (m.divisors ×ˢ n.divisors)
    (fun p : ℕ × ℕ => if Odd (p.1 * p.2) then f (p.1 * p.2) else 0)]
  simp only [Finset.sum_product, Nat.odd_mul]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : Odd a <;> simp [h]

private theorem eval_signed_odd_sum (n : ℕ) (hn : 1 ≤ n) (x : ℤ) (g : ℤ → ℤ)
    (heval : ∀ k : ℕ, (chebyshevCPartialSum k).eval x = g k)
    (hreflect : ∀ r : ℤ, g (-r - 1) = -g r) :
    (kasselReutenauerPoly n).eval x =
      ∑ d ∈ n.divisors.filter Odd, g (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) := by
  classical
  rw [kasselReutenauerPoly_eq_oddDivisor_sum n hn]
  simp only [eval_sub, eval_finsetSum, Finset.sum_filter, apply_ite, heval, eval_zero]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases ho : Odd d
  · simp only [ho, true_and, ite_true]
    set r : ℤ := ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)
    by_cases hr : 0 ≤ r
    · simp only [hr, not_lt.mpr hr, ite_true, ite_false, sub_zero]
      rw [Int.toNat_of_nonneg hr]
    · have hr' : 0 ≤ -r - 1 := by omega
      simp only [hr, lt_of_not_ge hr, ite_false, ite_true, zero_sub]
      rw [Int.toNat_of_nonneg hr', hreflect, neg_neg]
  · simp [ho]

private theorem eval_two_odd_sum (n : ℕ) (hn : 1 ≤ n) :
    (kasselReutenauerPoly n).eval (2 : ℤ) =
      ∑ d ∈ n.divisors.filter Odd, (2 * ((n / d : ℕ) : ℤ) - (d : ℤ)) := by
  classical
  rw [eval_signed_odd_sum n hn 2 (fun r => 2 * r + 1) partial_sum_two (by intro r; ring)]
  apply Finset.sum_congr rfl
  intro d hd
  have hhalf : 2 * (((d + 1) / 2 : ℕ) : ℤ) = (d : ℤ) + 1 := by
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hd).2
    omega
  omega

private theorem odd_divisor_sum_mul (m n : ℕ) (hmn : m.Coprime n) :
    (∑ d ∈ (m * n).divisors.filter Odd, (d : ℤ)) =
      (∑ a ∈ m.divisors.filter Odd, (a : ℤ)) *
        (∑ b ∈ n.divisors.filter Odd, (b : ℤ)) := by
  rw [odd_sum_product m n hmn, Finset.sum_mul_sum]
  simp only [Nat.cast_mul]

private theorem odd_cofactor_sum_mul (m n : ℕ) (hmn : m.Coprime n) :
    (∑ d ∈ (m * n).divisors.filter Odd, ((m * n / d : ℕ) : ℤ)) =
      (∑ a ∈ m.divisors.filter Odd, ((m / a : ℕ) : ℤ)) *
        (∑ b ∈ n.divisors.filter Odd, ((n / b : ℕ) : ℤ)) := by
  rw [odd_sum_product m n hmn, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hma := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1)
  have hnb := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1)
  have hab : a * b ≠ 0 := mul_ne_zero
    (Nat.pos_of_mem_divisors (Finset.mem_filter.mp ha).1).ne'
    (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1).ne'
  have heq : m * n = (m / a * (n / b)) * (a * b) := by
    calc
      m * n = (a * (m / a)) * (b * (n / b)) := by rw [hma, hnb]
      _ = (m / a * (n / b)) * (a * b) := by ring
  rw [heq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hab), Nat.cast_mul]

private theorem odd_cofactor_sum_eq (n : ℕ) (ho : Odd n) :
    (∑ d ∈ n.divisors.filter Odd, ((n / d : ℕ) : ℤ)) =
      ∑ d ∈ n.divisors.filter Odd, (d : ℤ) := by
  have hf : n.divisors.filter Odd = n.divisors := by
    apply Finset.filter_eq_self.mpr
    intro d hd
    exact ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
  rw [hf, Nat.sum_div_divisors]

private theorem eval_two_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m.Coprime n) :
    (kasselReutenauerPoly (m * n)).eval (2 : ℤ) =
      (kasselReutenauerPoly m).eval (2 : ℤ) *
        (kasselReutenauerPoly n).eval (2 : ℤ) := by
  have hmnpos : 1 ≤ m * n := by simpa using Nat.mul_le_mul hm hn
  rw [eval_two_odd_sum (m * n) hmnpos, eval_two_odd_sum m hm, eval_two_odd_sum n hn]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [odd_cofactor_sum_mul m n hmn, odd_divisor_sum_mul m n hmn]
  have ho : Odd m ∨ Odd n := by
    by_contra h
    have he := Nat.even_or_odd m
    have he' := Nat.even_or_odd n
    have hd : 2 ∣ m.gcd n := Nat.dvd_gcd
      ((even_iff_two_dvd).mp (he.resolve_right (fun x => h (Or.inl x))))
      ((even_iff_two_dvd).mp (he'.resolve_right (fun x => h (Or.inr x))))
    rw [hmn.gcd_eq_one] at hd
    norm_num at hd
  rcases ho with ho | ho
  · rw [odd_cofactor_sum_eq m ho]
    ring
  · rw [odd_cofactor_sum_eq n ho]
    ring

private theorem aeval_int (p : ℤ[X]) (x : ℤ) :
    aeval (x : ℂ) p = ((p.eval x : ℤ) : ℂ) := by
  have h (z : ℤ) : algebraMap ℤ ℂ z = (z : ℂ) := by simp
  simpa only [h] using
    (aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) x p)

private theorem root_one (q : ℂ) (hq : IsPrimitiveRoot q 1) : q + q⁻¹ = 2 := by
  have h := IsPrimitiveRoot.one_right_iff.mp hq
  norm_num [h]

private theorem norm_mul_one (q : ℂ) (hq : IsPrimitiveRoot q 1) (m n : ℕ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m.Coprime n) :
    ‖aeval (q + q⁻¹) (kasselReutenauerPoly (m * n))‖ =
      ‖aeval (q + q⁻¹) (kasselReutenauerPoly m)‖ *
        ‖aeval (q + q⁻¹) (kasselReutenauerPoly n)‖ := by
  rw [root_one q hq]
  change ‖aeval ((2 : ℤ) : ℂ) (kasselReutenauerPoly (m * n))‖ =
    ‖aeval ((2 : ℤ) : ℂ) (kasselReutenauerPoly m)‖ *
      ‖aeval ((2 : ℤ) : ℂ) (kasselReutenauerPoly n)‖
  rw [aeval_int, aeval_int, aeval_int, eval_two_mul m n hm hn hmn, Int.cast_mul, norm_mul]

private theorem partial_sum_neg_two (r : ℕ) :
    (chebyshevCPartialSum r).eval (-2 : ℤ) = ((r : ℤ).negOnePow : ℤ) := by
  induction r with
  | zero => simp [chebyshevCPartialSum_zero]
  | succ r ih =>
    rw [chebyshevCPartialSum_succ, eval_add, ih, Chebyshev.C_eval_neg_two]
    simp [Nat.cast_add, Int.negOnePow_add, Int.coe_negOnePow_natCast]
    ring

private theorem eval_neg_two_odd_sum (n : ℕ) (hn : 1 ≤ n) :
    (kasselReutenauerPoly n).eval (-2 : ℤ) =
      ∑ d ∈ n.divisors.filter Odd,
        ((((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)).negOnePow : ℤ) := by
  apply eval_signed_odd_sum n hn (-2) (fun r => (r.negOnePow : ℤ)) partial_sum_neg_two
  intro r
  simp [Int.negOnePow_sub, Int.negOnePow_neg]

private theorem neg_two_summand (n d : ℕ) (hd : d ∈ n.divisors) (ho : Odd d) :
    ((((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)).negOnePow : ℤ) =
      (((n : ℤ) + 1).negOnePow : ℤ) * ZMod.χ₄ (d : ZMod 4) := by
  have hod : d % 2 = 1 := Nat.odd_iff.mp ho
  rw [ZMod.χ₄_eq_neg_one_pow hod, ← Int.coe_negOnePow_natCast,
    ← Units.val_mul, ← Int.negOnePow_add]
  apply congrArg Units.val
  apply (Int.negOnePow_eq_iff _ _).mpr
  have hp := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hp' := congrArg (fun t : ℕ => t % 2) hp
  simp only [Nat.mul_mod, hod, one_mul, Nat.mod_mod] at hp'
  rw [Int.even_iff]
  omega

private theorem eval_neg_two_character (n : ℕ) (hn : 1 ≤ n) :
    (kasselReutenauerPoly n).eval (-2 : ℤ) =
      (((n : ℤ) + 1).negOnePow : ℤ) *
        ∑ d ∈ n.divisors.filter Odd, ZMod.χ₄ (d : ZMod 4) := by
  rw [eval_neg_two_odd_sum n hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  exact neg_two_summand n d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2

private theorem character_sum_mul (N m n : ℕ) [NeZero N] (χ : MulChar (ZMod N) ℤ)
    (hmn : m.Coprime n) :
    (∑ d ∈ (m * n).divisors.filter Odd, χ (d : ZMod N)) =
      (∑ a ∈ m.divisors.filter Odd, χ (a : ZMod N)) *
        (∑ b ∈ n.divisors.filter Odd, χ (b : ZMod N)) := by
  rw [odd_sum_product m n hmn, Finset.sum_mul_sum]
  simp only [Nat.cast_mul, map_mul]

private theorem norm_neg_one_pow (r : ℤ) : ‖((r.negOnePow : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or r.negOnePow with h | h <;> simp [h]

private theorem norm_neg_two_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m.Coprime n) :
    ‖aeval ((-2 : ℤ) : ℂ) (kasselReutenauerPoly (m * n))‖ =
      ‖aeval ((-2 : ℤ) : ℂ) (kasselReutenauerPoly m)‖ *
        ‖aeval ((-2 : ℤ) : ℂ) (kasselReutenauerPoly n)‖ := by
  have hpos : 1 ≤ m * n := by simpa using Nat.mul_le_mul hm hn
  rw [aeval_int, aeval_int, aeval_int, eval_neg_two_character (m * n) hpos,
    eval_neg_two_character m hm, eval_neg_two_character n hn]
  simp only [Int.cast_mul, norm_mul, norm_neg_one_pow, one_mul]
  rw [character_sum_mul 4 m n ZMod.χ₄ hmn, Int.cast_mul, norm_mul]

private theorem partial_sum_zero (k : ℕ) :
    (chebyshevCPartialSum k).eval (0 : ℤ) = ZMod.χ₈' ((2 * (k : ℤ) + 1 : ℤ) : ZMod 8) := by
  have hs (z : ZMod 8) : ZMod.χ₈' (z + 4) = -ZMod.χ₈' z := by
    revert z
    decide
  induction k using Nat.twoStepInduction with
  | zero => simp [chebyshevCPartialSum_zero]
  | one =>
    rw [chebyshevCPartialSum_one_two.1]
    norm_num
  | more k ih _ =>
    rw [chebyshevCPartialSum_recurrence (k + 1) (by omega)]
    simp only [eval_sub, eval_mul, eval_X, zero_mul, zero_sub, Nat.add_sub_cancel, ih]
    have heq : ((2 * ((k + 2 : ℕ) : ℤ) + 1 : ℤ) : ZMod 8) =
        ((2 * (k : ℤ) + 1 : ℤ) : ZMod 8) + 4 := by push_cast; ring
    rw [heq, hs]

private theorem zero_summand (n d : ℕ) (hd : d ∈ n.divisors) (ho : Odd d) :
    ZMod.χ₈' ((2 * (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) + 1 : ℤ) : ZMod 8) =
      ZMod.χ₈' ((2 * (n : ℤ) - 1 : ℤ) : ZMod 8) * ZMod.χ₈' (d : ZMod 8) := by
  have hfinite : ∀ c d : ZMod 8, d.val % 2 = 1 →
      ZMod.χ₈' (2 * c - d) = ZMod.χ₈' (2 * (d * c) - 1) * ZMod.χ₈' d := by decide
  have hod : (d : ZMod 8).val % 2 = 1 := by
    rw [ZMod.val_natCast]
    have h := Nat.odd_iff.mp ho
    omega
  have hhalf : 2 * (((d + 1) / 2 : ℕ) : ℤ) = (d : ℤ) + 1 := by
    obtain ⟨j, hj⟩ := ho
    omega
  have heq : (2 * (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) + 1 : ℤ) =
      2 * ((n / d : ℕ) : ℤ) - d := by omega
  rw [heq]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
  have hp : (d : ZMod 8) * (n / d : ℕ) = (n : ZMod 8) := by
    simpa only [Nat.cast_mul] using
      congrArg (fun t : ℕ => (t : ZMod 8))
        (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
  simpa only [hp] using hfinite (n / d) d hod

private theorem eval_zero_character (n : ℕ) (hn : 1 ≤ n) :
    (kasselReutenauerPoly n).eval (0 : ℤ) =
      ZMod.χ₈' ((2 * (n : ℤ) - 1 : ℤ) : ZMod 8) *
        ∑ d ∈ n.divisors.filter Odd, ZMod.χ₈' (d : ZMod 8) := by
  have hreflect (r : ℤ) : ZMod.χ₈' ((2 * (-r - 1) + 1 : ℤ) : ZMod 8) =
      -ZMod.χ₈' ((2 * r + 1 : ℤ) : ZMod 8) := by
    have heq : 2 * (-r - 1) + 1 = -(2 * r + 1) := by ring
    rw [heq, Int.cast_neg, ← neg_one_mul, map_mul]
    have h : ZMod.χ₈' (-1 : ZMod 8) = -1 := by decide
    rw [h, neg_one_mul]
  rw [eval_signed_odd_sum n hn 0 (fun r => ZMod.χ₈' ((2 * r + 1 : ℤ) : ZMod 8))
    partial_sum_zero hreflect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  exact zero_summand n d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2

private theorem norm_zero_sign (n : ℕ) :
    ‖(ZMod.χ₈' ((2 * (n : ℤ) - 1 : ℤ) : ZMod 8) : ℂ)‖ = 1 := by
  have h : ZMod.χ₈' ((2 * (n : ℤ) - 1 : ℤ) : ZMod 8) = 1 ∨
      ZMod.χ₈' ((2 * (n : ℤ) - 1 : ℤ) : ZMod 8) = -1 := by
    rw [ZMod.χ₈'_int_eq_if_mod_eight]
    have hodd : (2 * (n : ℤ) - 1) % 2 ≠ 0 := by omega
    simp only [hodd, ite_false]
    split_ifs <;> simp
  rcases h with h | h <;> rw [h] <;> simp

private theorem norm_zero_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m.Coprime n) :
    ‖aeval ((0 : ℤ) : ℂ) (kasselReutenauerPoly (m * n))‖ =
      ‖aeval ((0 : ℤ) : ℂ) (kasselReutenauerPoly m)‖ *
        ‖aeval ((0 : ℤ) : ℂ) (kasselReutenauerPoly n)‖ := by
  have hpos : 1 ≤ m * n := by simpa using Nat.mul_le_mul hm hn
  rw [aeval_int, aeval_int, aeval_int, eval_zero_character (m * n) hpos,
    eval_zero_character m hm, eval_zero_character n hn]
  simp only [Int.cast_mul, norm_mul, norm_zero_sign, one_mul]
  rw [character_sum_mul 8 m n ZMod.χ₈' hmn, Int.cast_mul, norm_mul]

private def character_three : MulChar (ZMod 3) ℤ := quadraticChar (ZMod 3)

private theorem character_three_two : character_three (2 : ZMod 3) = -1 := by decide

private theorem character_three_finite (c d : ZMod 3) :
    character_three (2 * c - d) =
      if c * d = 0 then -character_three d - character_three c
      else if c * d = 1 then character_three d else 0 := by
  revert c d
  decide

private theorem even_divisor_sum (n : ℕ) (hn : 1 ≤ n) (he : Even n) (f : ℕ → ℤ) :
    ∑ d ∈ n.divisors.filter Even, f d = ∑ d ∈ (n / 2).divisors, f (2 * d) := by
  classical
  have h2n : n = 2 * (n / 2) := by obtain ⟨j, hj⟩ := he; omega
  have hn2 : n / 2 ≠ 0 := by omega
  apply Finset.sum_bij (fun d _ => d / 2)
  · intro d hd
    obtain ⟨hd, he⟩ := Finset.mem_filter.mp hd
    have h2d : d = 2 * (d / 2) := by obtain ⟨j, hj⟩ := he; omega
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hn2⟩
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
    refine ⟨k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      2 * (n / 2) = n := h2n.symm
      _ = d * k := hk
      _ = (2 * (d / 2)) * k := congrArg (fun t => t * k) h2d
      _ = 2 * (d / 2 * k) := by ring
  · intro a ha b hb hab
    have hae := (Finset.mem_filter.mp ha).2
    have hbe := (Finset.mem_filter.mp hb).2
    obtain ⟨j, hj⟩ := hae
    obtain ⟨k, hk⟩ := hbe
    omega
  · intro e he
    have hediv := Nat.dvd_of_mem_divisors he
    have hd : 2 * e ∈ n.divisors.filter Even := by
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, even_two_mul e⟩
      rw [h2n]
      exact Nat.mul_dvd_mul_left 2 hediv
    exact ⟨2 * e, hd, by omega⟩
  · intro d hd
    obtain ⟨_, ⟨j, hj⟩⟩ := Finset.mem_filter.mp hd
    congr 1
    omega

private noncomputable def character_three_sum (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, character_three (d : ZMod 3)

private theorem parity_sum (n : ℕ) (f : ℕ → ℤ) :
    (∑ d ∈ n.divisors.filter Odd, f d) + (∑ d ∈ n.divisors.filter Even, f d) =
      ∑ d ∈ n.divisors, f d := by
  classical
  simpa only [Nat.not_odd_iff_even] using
    Finset.sum_filter_add_sum_filter_not n.divisors Odd f

private theorem character_three_sum_zero (n : ℕ) (hn : (n : ZMod 3) = 2) :
    character_three_sum n = 0 := by
  have hfinite : ∀ c d : ZMod 3, c * d = 2 → character_three c = -character_three d := by
    decide
  have hs : (∑ d ∈ n.divisors, character_three (n / d : ℕ)) = -character_three_sum n := by
    rw [character_three_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hp : (n / d : ℕ) * (d : ZMod 3) = (n : ZMod 3) := by
      simpa only [Nat.cast_mul] using congrArg (fun t : ℕ => (t : ZMod 3))
        (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd))
    exact hfinite _ _ (hp.trans hn)
  rw [Nat.sum_div_divisors n (fun d : ℕ => character_three (d : ZMod 3))] at hs
  change character_three_sum n = -character_three_sum n at hs
  omega

private theorem odd_character_three_sum (n : ℕ) (hn : 1 ≤ n) (he : Even n) :
    (∑ d ∈ n.divisors.filter Odd, character_three (d : ZMod 3)) =
      character_three_sum n + character_three_sum (n / 2) := by
  have h := parity_sum n (fun d => character_three (d : ZMod 3))
  rw [even_divisor_sum n hn he] at h
  simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul, character_three_two, neg_one_mul,
    Finset.sum_neg_distrib] at h
  change _ - character_three_sum (n / 2) = character_three_sum n at h
  omega

private theorem odd_cofactor_three_sum (n : ℕ) (hn : 1 ≤ n) (he : Even n) :
    (∑ d ∈ n.divisors.filter Odd, character_three (n / d : ℕ)) =
      character_three_sum n - character_three_sum (n / 2) := by
  have h := parity_sum n (fun d => character_three (n / d : ℕ))
  rw [even_divisor_sum n hn he] at h
  simp only [← Nat.div_div_eq_div_mul] at h
  rw [Nat.sum_div_divisors (n / 2) (fun d : ℕ => character_three (d : ZMod 3)),
    Nat.sum_div_divisors n (fun d : ℕ => character_three (d : ZMod 3))] at h
  change _ + character_three_sum (n / 2) = character_three_sum n at h
  omega

private theorem odd_character_three_pair (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors.filter Odd, character_three (d : ZMod 3)) +
      (∑ d ∈ n.divisors.filter Odd, character_three (n / d : ℕ)) =
        2 * character_three_sum n := by
  rcases Nat.even_or_odd n with he | ho
  · rw [odd_character_three_sum n hn he, odd_cofactor_three_sum n hn he]
    ring
  · have hf : n.divisors.filter Odd = n.divisors := by
      apply Finset.filter_eq_self.mpr
      intro d hd
      exact ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    rw [hf, Nat.sum_div_divisors n (fun d : ℕ => character_three (d : ZMod 3))]
    change character_three_sum n + character_three_sum n = _
    ring

private theorem odd_character_three_eq_sum (n : ℕ) (hn : 1 ≤ n)
    (hcast : (n : ZMod 3) = 1) :
    (∑ d ∈ n.divisors.filter Odd, character_three (d : ZMod 3)) =
      character_three_sum n := by
  rcases Nat.even_or_odd n with he | ho
  · rw [odd_character_three_sum n hn he]
    have h2 : (n / 2 : ℕ) = (2 : ZMod 3) := by
      have h2n : n = 2 * (n / 2) := by obtain ⟨j, hj⟩ := he; omega
      have hp : (2 : ZMod 3) * (n / 2 : ℕ) = 1 := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, hcast] using
          congrArg (fun t : ℕ => (t : ZMod 3)) h2n.symm
      have hfinite : ∀ z : ZMod 3, 2 * z = 1 → z = 2 := by decide
      exact hfinite _ hp
    rw [character_three_sum_zero (n / 2) h2, add_zero]
  · have hf : n.divisors.filter Odd = n.divisors := by
      apply Finset.filter_eq_self.mpr
      intro d hd
      exact ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    rw [hf]
    rfl

private theorem partial_sum_neg_one (k : ℕ) :
    (chebyshevCPartialSum k).eval (-1 : ℤ) =
      character_three ((2 * (k : ℤ) + 1 : ℤ) : ZMod 3) := by
  have hs (j : ℕ) : (chebyshevCPartialSum (j + 3)).eval (-1 : ℤ) =
      (chebyshevCPartialSum j).eval (-1 : ℤ) := by
    rw [chebyshevCPartialSum_recurrence (j + 2) (by omega),
      chebyshevCPartialSum_recurrence (j + 1) (by omega)]
    simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega,
      eval_sub, eval_mul, eval_X]
    ring
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | k
    · simp [chebyshevCPartialSum_zero]
    · rw [chebyshevCPartialSum_one_two.1]
      norm_num
      decide
    · rw [chebyshevCPartialSum_one_two.2]
      norm_num
      decide
    · change (chebyshevCPartialSum (k + 3)).eval (-1 : ℤ) = _
      rw [hs, ih k (by omega)]
      congr 1
      push_cast
      ring_nf
      rw [show (7 : ZMod 3) = 1 by decide]

private theorem eval_neg_one_sum (n : ℕ) (hn : 1 ≤ n) :
    (kasselReutenauerPoly n).eval (-1 : ℤ) =
      if (n : ZMod 3) = 0 then -2 * character_three_sum n
      else character_three_sum n := by
  have hreflect (r : ℤ) : character_three ((2 * (-r - 1) + 1 : ℤ) : ZMod 3) =
      -character_three ((2 * r + 1 : ℤ) : ZMod 3) := by
    have heq : 2 * (-r - 1) + 1 = -(2 * r + 1) := by ring
    rw [heq, Int.cast_neg, ← neg_one_mul, map_mul]
    have h : character_three (-1 : ZMod 3) = -1 := by decide
    rw [h, neg_one_mul]
  rw [eval_signed_odd_sum n hn (-1)
    (fun r => character_three ((2 * r + 1 : ℤ) : ZMod 3)) partial_sum_neg_one hreflect]
  have hs (d : ℕ) (hd : d ∈ n.divisors.filter Odd) :
      character_three ((2 * (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) + 1 : ℤ) : ZMod 3) =
        if (n : ZMod 3) = 0 then -character_three (d : ZMod 3) -
          character_three (n / d : ℕ)
        else if (n : ZMod 3) = 1 then character_three (d : ZMod 3) else 0 := by
    have ho := (Finset.mem_filter.mp hd).2
    have hhalf : 2 * (((d + 1) / 2 : ℕ) : ℤ) = (d : ℤ) + 1 := by
      obtain ⟨j, hj⟩ := ho
      omega
    have heq : 2 * (((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) + 1 =
        2 * ((n / d : ℕ) : ℤ) - d := by omega
    rw [heq]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    have hp : (n / d : ℕ) * (d : ZMod 3) = (n : ZMod 3) := by
      simpa only [Nat.cast_mul] using congrArg (fun t : ℕ => (t : ZMod 3))
        (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1))
    simpa only [hp] using character_three_finite (n / d : ℕ) d
  rw [Finset.sum_congr rfl hs]
  by_cases hz : (n : ZMod 3) = 0
  · simp only [hz, ite_true, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hpair := odd_character_three_pair n hn
    omega
  · by_cases h1 : (n : ZMod 3) = 1
    · simp only [h1, ite_true]
      exact odd_character_three_eq_sum n hn h1
    · have h2 : (n : ZMod 3) = 2 := by
        have hfinite : ∀ z : ZMod 3, z ≠ 0 → z ≠ 1 → z = 2 := by decide
        exact hfinite _ hz h1
      simp only [hz, h1, ite_false, Finset.sum_const_zero]
      exact (character_three_sum_zero n h2).symm

private theorem character_three_sum_mul (m n : ℕ) (hmn : m.Coprime n) :
    character_three_sum (m * n) = character_three_sum m * character_three_sum n := by
  simp only [character_three_sum]
  rw [hmn.divisors_mul, Finset.sum_map]
  change (∑ p ∈ (m.divisors ×ˢ n.divisors).attach,
    character_three ((p.val.1 * p.val.2 : ℕ) : ZMod 3)) = _
  rw [Finset.sum_attach (m.divisors ×ˢ n.divisors)
    (fun p : ℕ × ℕ => character_three ((p.1 * p.2 : ℕ) : ZMod 3))]
  simp only [Nat.cast_mul, map_mul, Finset.sum_product, Finset.sum_mul_sum]

private theorem eval_neg_one_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m.Coprime n) :
    (kasselReutenauerPoly (m * n)).eval (-1 : ℤ) =
      (kasselReutenauerPoly m).eval (-1 : ℤ) *
        (kasselReutenauerPoly n).eval (-1 : ℤ) := by
  have hpos : 1 ≤ m * n := by simpa using Nat.mul_le_mul hm hn
  rw [eval_neg_one_sum (m * n) hpos, eval_neg_one_sum m hm, eval_neg_one_sum n hn,
    character_three_sum_mul m n hmn]
  have hnot : ¬ ((m : ZMod 3) = 0 ∧ (n : ZMod 3) = 0) := by
    rintro ⟨hm0, hn0⟩
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff m 3).mp hm0)
      ((ZMod.natCast_eq_zero_iff n 3).mp hn0)
    rw [hmn.gcd_eq_one] at hd
    norm_num at hd
  simp only [Nat.cast_mul, mul_eq_zero]
  by_cases hm0 : (m : ZMod 3) = 0 <;> by_cases hn0 : (n : ZMod 3) = 0
  · exact (hnot ⟨hm0, hn0⟩).elim
  all_goals simp only [hm0, hn0, false_or, or_false, ite_true, ite_false]
  all_goals ring

private theorem norm_neg_one_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m.Coprime n) :
    ‖aeval ((-1 : ℤ) : ℂ) (kasselReutenauerPoly (m * n))‖ =
      ‖aeval ((-1 : ℤ) : ℂ) (kasselReutenauerPoly m)‖ *
        ‖aeval ((-1 : ℤ) : ℂ) (kasselReutenauerPoly n)‖ := by
  rw [aeval_int, aeval_int, aeval_int, eval_neg_one_mul m n hm hn hmn, Int.cast_mul, norm_mul]

private theorem root_two (q : ℂ) (hq : IsPrimitiveRoot q 2) : q + q⁻¹ = -2 := by
  have h := hq.eq_neg_one_of_two_right
  norm_num [h]

private theorem root_three (q : ℂ) (hq : IsPrimitiveRoot q 3) : q + q⁻¹ = -1 := by
  have hzero : q ^ 2 + q + 1 = 0 := by
    calc
      q ^ 2 + q + 1 = ∑ i ∈ Finset.range 3, q ^ i := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
        ring
      _ = 0 := hq.geom_sum_eq_zero (by norm_num : 1 < 3)
  have hq0 : q ≠ 0 := by intro h; simp [h] at hzero
  apply (mul_right_cancel₀ hq0)
  rw [add_mul, inv_mul_cancel₀ hq0]
  linear_combination hzero

private theorem root_four (q : ℂ) (hq : IsPrimitiveRoot q 4) : q + q⁻¹ = 0 := by
  have hp : q ^ 4 = 1 := hq.pow_eq_one
  have hne : q ^ 2 ≠ 1 := by
    intro h
    have hd := hq.dvd_of_pow_eq_one 2 h
    norm_num at hd
  have hs : q ^ 2 = -1 := by
    have hmul : (q ^ 2 - 1) * (q ^ 2 + 1) = 0 := by
      calc
        _ = q ^ 4 - 1 := by ring
        _ = 0 := by rw [hp]; ring
    have hz := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    linear_combination hz
  have hq0 : q ≠ 0 := by intro h; simp [h] at hp
  apply (mul_right_cancel₀ hq0)
  rw [add_mul, inv_mul_cancel₀ hq0, zero_mul]
  linear_combination hs
@[expose] public section

/-- **Multiplicativity at roots of unity of order at most 4.** Let $q \in \mathbb{C}$ be a primitive
$d$-th root of unity with $d \in \{1, 2, 3, 4\}$, and let $\bar P_n$ be the Kassel–Reutenauer
polynomials. Then for all coprime integers $m, n \ge 1$,
$$
|\bar P_{mn}(q + q^{-1})| = |\bar P_m(q + q^{-1})| \, |\bar P_n(q + q^{-1})|.
$$

Since $|q| = 1$, $|\bar P_n(q + q^{-1})|$ is the absolute value $|P_n(q)|$ of the paper's
polynomial $P_n(q) = q^{n-1} \bar P_n(q + q^{-1})$, so $n \mapsto |P_n(q)|$ is multiplicative.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 2.2
(`jis-2026-26.4.4-prop-2`). -/
public theorem kasselReutenauerPoly_norm_multiplicative_rootOfUnity (q : ℂ) (d : ℕ)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) (hq : IsPrimitiveRoot q d) (m n : ℕ) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hmn : m.Coprime n) :
    ‖aeval (q + q⁻¹) (kasselReutenauerPoly (m * n))‖ =
      ‖aeval (q + q⁻¹) (kasselReutenauerPoly m)‖ * ‖aeval (q + q⁻¹) (kasselReutenauerPoly n)‖
    := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact norm_mul_one q hq m n hm hn hmn
  · rw [root_two q hq]
    simpa only [Int.cast_neg, Int.cast_ofNat] using norm_neg_two_mul m n hm hn hmn
  · rw [root_three q hq]
    simpa only [Int.cast_neg, Int.cast_one] using norm_neg_one_mul m n hm hn hmn
  · rw [root_four q hq]
    simpa only [Int.cast_zero] using norm_zero_mul m n hm hn hmn

end

end MetaMathlibExt
