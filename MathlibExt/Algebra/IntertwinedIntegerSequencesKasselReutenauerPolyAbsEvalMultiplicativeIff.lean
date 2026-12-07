/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination


/-!
# Absolute multiplicativity of Kassel–Reutenauer evaluations

The coprime pairs `(2, 3)` and `(2, 5)` restrict the possible evaluation integers.
For the reverse implication, the odd-divisor formula identifies evaluation at `2` with the sum
of divisors and the other three evaluations, up to sign and a factor at `3`, with sums of
quadratic characters. These divisor sums are multiplicative on coprime positive indices.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 2.5
(arXiv:2507.15780).
-/

open Polynomial

namespace MetaMathlibExt

private theorem partial_eval_recurrence (N : ℤ) (k : ℕ) :
    (chebyshevCPartialSum (k + 2)).eval N =
      N * (chebyshevCPartialSum (k + 1)).eval N - (chebyshevCPartialSum k).eval N := by
  rw [chebyshevCPartialSum_recurrence (k + 1) (by omega)]
  simp

private theorem partial_eval_five (N : ℤ) :
    (chebyshevCPartialSum 5).eval N = N ^ 5 + N ^ 4 - 4 * N ^ 3 - 3 * N ^ 2 + 3 * N + 1 := by
  have h0 : (chebyshevCPartialSum 0).eval N = 1 := by simp [chebyshevCPartialSum_zero]
  have h1 : (chebyshevCPartialSum 1).eval N = N + 1 := by
    simp [chebyshevCPartialSum_one_two.1]
  have h2 := partial_eval_recurrence N 0
  have h3 := partial_eval_recurrence N 1
  have h4 := partial_eval_recurrence N 2
  have h5 := partial_eval_recurrence N 3
  norm_num only at h2 h3 h4 h5
  rw [h5, h4, h3, h2, h1, h0]
  ring

private theorem small_evaluations (N : ℤ) :
    (kasselReutenauerPoly 2).eval N = N + 1 ∧
    (kasselReutenauerPoly 3).eval N = N ^ 2 + N - 2 ∧
    (kasselReutenauerPoly 6).eval N = N ^ 5 + N ^ 4 - 4 * N ^ 3 - 3 * N ^ 2 + 3 * N + 2 := by
  have h2p : (Nat.divisors 2).filter (fun d => Odd d ∧
      0 ≤ ((2 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1} := by decide
  have h2n : (Nat.divisors 2).filter (fun d => Odd d ∧
      ((2 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = ∅ := by decide
  have h3p : (Nat.divisors 3).filter (fun d => Odd d ∧
      0 ≤ ((3 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1} := by decide
  have h3n : (Nat.divisors 3).filter (fun d => Odd d ∧
      ((3 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = {3} := by decide
  have h6p : (Nat.divisors 6).filter (fun d => Odd d ∧
      0 ≤ ((6 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1, 3} := by decide
  have h6n : (Nat.divisors 6).filter (fun d => Odd d ∧
      ((6 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = ∅ := by decide
  constructor
  · rw [kasselReutenauerPoly_eq_oddDivisor_sum 2 (by decide), h2p, h2n]
    norm_num [chebyshevCPartialSum_one_two.1]
  constructor
  · rw [kasselReutenauerPoly_eq_oddDivisor_sum 3 (by decide), h3p, h3n]
    norm_num [chebyshevCPartialSum_one_two.2, chebyshevCPartialSum_zero]
    ring
  · rw [kasselReutenauerPoly_eq_oddDivisor_sum 6 (by decide), h6p, h6n]
    norm_num [partial_eval_five, chebyshevCPartialSum_zero]
    ring

private theorem obstruction_at_one :
    |(kasselReutenauerPoly 10).eval (1 : ℤ)| ≠
      |(kasselReutenauerPoly 2).eval (1 : ℤ)| * |(kasselReutenauerPoly 5).eval (1 : ℤ)| := by
  have h0 : (chebyshevCPartialSum 0).eval (1 : ℤ) = 1 := by
    simp [chebyshevCPartialSum_zero]
  have h1 : (chebyshevCPartialSum 1).eval (1 : ℤ) = 2 := by
    norm_num [chebyshevCPartialSum_one_two.1]
  have h2 : (chebyshevCPartialSum 2).eval (1 : ℤ) = 1 := by
    simpa [h1, h0] using partial_eval_recurrence 1 0
  have h3 : (chebyshevCPartialSum 3).eval (1 : ℤ) = -1 := by
    simpa [h2, h1] using partial_eval_recurrence 1 1
  have h4 : (chebyshevCPartialSum 4).eval (1 : ℤ) = -2 := by
    simpa [h3, h2] using partial_eval_recurrence 1 2
  have h5 : (chebyshevCPartialSum 5).eval (1 : ℤ) = -1 := by
    simpa [h4, h3] using partial_eval_recurrence 1 3
  have h6 : (chebyshevCPartialSum 6).eval (1 : ℤ) = 1 := by
    simpa [h5, h4] using partial_eval_recurrence 1 4
  have h7 : (chebyshevCPartialSum 7).eval (1 : ℤ) = 2 := by
    simpa [h6, h5] using partial_eval_recurrence 1 5
  have h8 : (chebyshevCPartialSum 8).eval (1 : ℤ) = 1 := by
    simpa [h7, h6] using partial_eval_recurrence 1 6
  have h9 : (chebyshevCPartialSum 9).eval (1 : ℤ) = -1 := by
    simpa [h8, h7] using partial_eval_recurrence 1 7
  have h5p : (Nat.divisors 5).filter (fun d => Odd d ∧
      0 ≤ ((5 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1} := by decide
  have h5n : (Nat.divisors 5).filter (fun d => Odd d ∧
      ((5 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = {5} := by decide
  have h10p : (Nat.divisors 10).filter (fun d => Odd d ∧
      0 ≤ ((10 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1} := by decide
  have h10n : (Nat.divisors 10).filter (fun d => Odd d ∧
      ((10 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = {5} := by decide
  rw [kasselReutenauerPoly_eq_oddDivisor_sum 5 (by decide), h5p, h5n,
    kasselReutenauerPoly_eq_oddDivisor_sum 10 (by decide), h10p, h10n,
    (small_evaluations 1).1]
  norm_num [h0, h1, h4, h9]

private theorem necessary_values (N : ℤ)
    (h : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m.Coprime n →
      |(kasselReutenauerPoly (m * n)).eval N| =
        |(kasselReutenauerPoly m).eval N| * |(kasselReutenauerPoly n).eval N|) :
    N = -2 ∨ N = -1 ∨ N = 0 ∨ N = 2 := by
  have h23 := h 2 3 (by decide) (by decide) (by decide)
  norm_num only at h23
  rw [(small_evaluations N).1, (small_evaluations N).2.1,
    (small_evaluations N).2.2, ← abs_mul] at h23
  have hc : N = -2 ∨ N = -1 ∨ N = 0 ∨ N = 1 ∨ N = 2 := by
    rcases abs_eq_abs.mp h23 with he | he
    · have hf : (N + 1) ^ 2 * (N - 1) * (N - 2) * (N + 2) = 0 := by
        linear_combination he
      simp only [mul_eq_zero, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] at hf
      omega
    · have hf : N * (N - 1) ^ 2 * (N + 1) * (N + 2) = 0 := by
        linear_combination he
      simp only [mul_eq_zero, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] at hf
      omega
  have hne : N ≠ 1 := by
    intro he
    subst N
    exact obstruction_at_one (h 2 5 (by decide) (by decide) (by decide))
  omega

private noncomputable def signedPartialEval (N r : ℤ) : ℤ :=
  if 0 ≤ r then (chebyshevCPartialSum r.toNat).eval N
    else -(chebyshevCPartialSum (-r - 1).toNat).eval N

private theorem eval_odd_sum (N : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    (kasselReutenauerPoly n).eval N = ∑ d ∈ n.divisors.filter Odd,
      signedPartialEval N ((n / d : ℕ) - ((d + 1) / 2 : ℕ)) := by
  classical
  rw [kasselReutenauerPoly_eq_oddDivisor_sum n hn]
  simp only [eval_sub, eval_finsetSum, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases ho : Odd d
  · simp only [ho, true_and, signedPartialEval]
    by_cases hr : 0 ≤ ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)
    · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_right (by omega)]
      simp
    · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_left (by omega)]
      simp
  · simp only [ho, false_and, ite_false, eval_zero, sub_self]

private def periodicEval (N r : ℤ) : ℤ :=
  if N = -2 then if r % 2 = 0 then 1 else -1
  else if N = -1 then if r % 3 = 0 then 1 else if r % 3 = 1 then 0 else -1
  else if r % 4 ≤ 1 then 1 else -1

private theorem partial_eval_periodic (N : ℤ) (hN : N = -2 ∨ N = -1 ∨ N = 0) (n : ℕ) :
    (chebyshevCPartialSum n).eval N = periodicEval N n := by
  rcases hN with rfl | rfl | rfl <;>
    induction n using Nat.twoStepInduction with
    | zero => norm_num [chebyshevCPartialSum_zero, periodicEval]
    | one => norm_num [chebyshevCPartialSum_one_two.1, periodicEval]
    | more n ih0 ih1 =>
      rw [partial_eval_recurrence, ih0, ih1]
      norm_num [periodicEval]
      split_ifs <;> omega

private theorem signed_eval_periodic (N : ℤ) (hN : N = -2 ∨ N = -1 ∨ N = 0) (r : ℤ) :
    signedPartialEval N r = periodicEval N r := by
  unfold signedPartialEval
  split_ifs with hr
  · rw [partial_eval_periodic N hN, Int.toNat_of_nonneg hr]
  · have hs : 0 ≤ -r - 1 := by omega
    rw [partial_eval_periodic N hN, Int.toNat_of_nonneg hs]
    rcases hN with rfl | rfl | rfl <;>
      norm_num [periodicEval] <;> split_ifs <;> omega

private theorem partial_eval_two (n : ℕ) :
    (chebyshevCPartialSum n).eval (2 : ℤ) = 2 * n + 1 := by
  induction n with
  | zero => simp [chebyshevCPartialSum_zero]
  | succ n ih =>
    rw [chebyshevCPartialSum_succ, eval_add, ih, Chebyshev.C_eval_two]
    push_cast
    ring

private theorem signed_eval_two (r : ℤ) : signedPartialEval 2 r = 2 * r + 1 := by
  unfold signedPartialEval
  split_ifs with hr
  · rw [partial_eval_two, Int.toNat_of_nonneg hr]
  · have hs : 0 ≤ -r - 1 := by omega
    rw [partial_eval_two, Int.toNat_of_nonneg hs]
    ring

private theorem coprime_character_sum (q : ℕ) [Nontrivial (ZMod q)]
    (χ : MulChar (ZMod q) ℤ) (m n : ℕ) (hmn : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, χ d) = (∑ d ∈ m.divisors, χ d) * ∑ d ∈ n.divisors, χ d := by
  let f : ArithmeticFunction ℤ := ⟨fun d => χ d, by simpa using χ.map_zero⟩
  have hf : f.IsMultiplicative := ⟨by simp [f], fun {a b} _ => by
    simp [f, Nat.cast_mul, map_mul]⟩
  have hs := (ArithmeticFunction.isMultiplicative_zeta.natCast.mul hf).map_mul_of_coprime hmn
  rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.coe_zeta_mul_apply] at hs
  simpa only [f, ArithmeticFunction.coe_mk] using hs

private theorem odd_divisor_balance (f : ℕ → ℤ) (c : ℤ)
    (hc : ∀ d : ℕ, f (2 * d) = c * f d) (n : ℕ) :
    (∑ d ∈ n.divisors.filter Odd, (f d - c * f (n / d))) =
      (1 - c) * ∑ d ∈ n.divisors, f d := by
  classical
  let D := n.divisorsAntidiagonal
  let E₁ := D.filter (fun p => ¬ Odd p.1)
  let E₂ := D.filter (fun p => ¬ Odd p.2)
  have half (a : ℕ) (ha : ¬ Odd a) : 2 * (a / 2) = a := by
    rw [Nat.odd_iff] at ha
    omega
  have hforward (p : ℕ × ℕ) (hp : p ∈ E₂) : (2 * p.1, p.2 / 2) ∈ E₁ := by
    obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hmem
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hn⟩, ?_⟩
    · change (2 * p.1) * (p.2 / 2) = n
      rw [show (2 * p.1) * (p.2 / 2) = p.1 * (2 * (p.2 / 2)) by ac_rfl,
        half p.2 he, hprod]
    · simp [Nat.odd_iff]
  have hbackward (p : ℕ × ℕ) (hp : p ∈ E₁) : (p.1 / 2, 2 * p.2) ∈ E₂ := by
    obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hmem
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hn⟩, ?_⟩
    · change (p.1 / 2) * (2 * p.2) = n
      rw [show (p.1 / 2) * (2 * p.2) = (2 * (p.1 / 2)) * p.2 by ac_rfl,
        half p.1 he, hprod]
    · simp [Nat.odd_iff]
  have heven : (∑ p ∈ E₁, f p.1) = c * ∑ p ∈ E₂, f p.1 := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij' (fun p _ => (2 * p.1, p.2 / 2))
      (fun p _ => (p.1 / 2, 2 * p.2)) hforward hbackward ?_ ?_ ?_
    · intro p hp
      apply Prod.ext
      · simp
      · exact half p.2 (Finset.mem_filter.mp hp).2
    · intro p hp
      apply Prod.ext
      · exact half p.1 (Finset.mem_filter.mp hp).2
      · simp
    · intro p _
      exact (hc p.1).symm
  have hswap : (∑ p ∈ D.filter (fun p => Odd p.1), f p.2) =
      ∑ p ∈ D.filter (fun p => Odd p.2), f p.1 := by
    simp only [Finset.sum_filter]
    change (∑ p ∈ n.divisorsAntidiagonal, if Odd p.1 then f p.2 else 0) = _
    conv_lhs => rw [← Nat.map_swap_divisorsAntidiagonal]
    rw [Finset.sum_map]
    rfl
  have hfirst := Finset.sum_filter_add_sum_filter_not D (fun p => Odd p.1) (fun p => f p.1)
  have hsecond := Finset.sum_filter_add_sum_filter_not D (fun p => Odd p.2) (fun p => f p.1)
  rw [Finset.sum_filter, ← Nat.sum_divisorsAntidiagonal
    (fun d b => if Odd d then f d - c * f b else 0), ← Finset.sum_filter]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]
  rw [← Nat.sum_divisorsAntidiagonal (fun d _ => f d)]
  change (∑ p ∈ D.filter (fun p => Odd p.1), f p.1) -
      c * (∑ p ∈ D.filter (fun p => Odd p.2), f p.1) = (1 - c) * ∑ p ∈ D, f p.1
  linear_combination hfirst - c * hsecond - heven

private theorem eval_two_divisor_sum (n : ℕ) (hn : 1 ≤ n) :
    (kasselReutenauerPoly n).eval (2 : ℤ) = ∑ d ∈ n.divisors, (d : ℤ) := by
  have hb := odd_divisor_balance (fun d : ℕ => (d : ℤ)) 2 (by intro d; push_cast; rfl) n
  calc
    (kasselReutenauerPoly n).eval (2 : ℤ) =
        ∑ d ∈ n.divisors.filter Odd, (2 * (n / d : ℕ) - (d : ℤ)) := by
      rw [eval_odd_sum 2 n hn]
      apply Finset.sum_congr rfl
      intro d hd
      rw [signed_eval_two]
      have ho := Nat.odd_iff.mp (Finset.mem_filter.mp hd).2
      omega
    _ = ∑ d ∈ n.divisors, (d : ℤ) := by
      have hneg : (∑ d ∈ n.divisors.filter Odd, (2 * (n / d : ℕ) - (d : ℤ))) =
          -(∑ d ∈ n.divisors.filter Odd, ((d : ℤ) - 2 * (n / d : ℕ))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro d _
        ring
      rw [hneg]
      linear_combination -hb

private def zeroSign (n : ℕ) : ℤ := if n % 4 = 1 ∨ n % 4 = 2 then 1 else -1

private theorem neg_two_term (d b : ℕ) (hd : Odd d) :
    periodicEval (-2) ((b : ℤ) - ((d + 1) / 2 : ℕ)) =
      (if (d * b) % 2 = 1 then 1 else -1) * ZMod.χ₄ d := by
  have ho := Nat.odd_iff.mp hd
  rw [Nat.mul_mod, ho]
  simp only [periodicEval, ZMod.χ₄_nat_eq_if_mod_four]
  norm_num
  split_ifs <;> omega

private theorem zero_term (d b : ℕ) (hd : Odd d) :
    periodicEval 0 ((b : ℤ) - ((d + 1) / 2 : ℕ)) = zeroSign (d * b) * ZMod.χ₈' d := by
  have ho := Nat.odd_iff.mp hd
  have hhalf : 2 * ((d + 1) / 2) = d + 1 := by omega
  have hd8 : d % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb4 : b % 4 < 4 := Nat.mod_lt _ (by decide)
  have hd4 : d % 4 = d % 8 % 4 := by omega
  rw [zeroSign, Nat.mul_mod, hd4]
  simp only [periodicEval, ZMod.χ₈'_nat_eq_if_mod_eight]
  norm_num only
  interval_cases hd' : d % 8 <;> interval_cases hb' : b % 4 <;>
    norm_num only [hd', hb', ho] <;> split_ifs <;> simp_all <;> omega

private theorem remove_odd_filter (f : ℕ → ℤ) (hf : ∀ d : ℕ, ¬ Odd d → f d = 0) (n : ℕ) :
    (∑ d ∈ n.divisors.filter Odd, f d) = ∑ d ∈ n.divisors, f d := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : Odd d
  · simp [hd]
  · simp [hd, hf d hd]

private theorem abs_eval_neg_two (n : ℕ) (hn : 1 ≤ n) :
    |(kasselReutenauerPoly n).eval (-2)| = |∑ d ∈ n.divisors, ZMod.χ₄ d| := by
  have heval : (kasselReutenauerPoly n).eval (-2) =
      (if n % 2 = 1 then 1 else -1) * ∑ d ∈ n.divisors.filter Odd, ZMod.χ₄ d := by
    rw [eval_odd_sum (-2) n hn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [signed_eval_periodic (-2) (by simp), neg_two_term d (n / d) (Finset.mem_filter.mp hd).2,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)]
  rw [heval, abs_mul, remove_odd_filter]
  · split_ifs <;> norm_num
  · intro d hd
    have he : d % 2 = 0 := by rw [Nat.odd_iff] at hd; omega
    rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left he]

private theorem abs_eval_zero (n : ℕ) (hn : 1 ≤ n) :
    |(kasselReutenauerPoly n).eval (0 : ℤ)| = |∑ d ∈ n.divisors, ZMod.χ₈' d| := by
  have heval : (kasselReutenauerPoly n).eval (0 : ℤ) =
      zeroSign n * ∑ d ∈ n.divisors.filter Odd, ZMod.χ₈' d := by
    rw [eval_odd_sum 0 n hn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [signed_eval_periodic 0 (by simp), zero_term d (n / d) (Finset.mem_filter.mp hd).2,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)]
  rw [heval, abs_mul, remove_odd_filter]
  · unfold zeroSign
    split_ifs <;> norm_num
  · intro d hd
    have he : d % 2 = 0 := by rw [Nat.odd_iff] at hd; omega
    rw [ZMod.χ₈'_nat_eq_if_mod_eight, ite_eq_left he]

private theorem char_three_residue (a : ℕ) :
    quadraticChar (ZMod 3) a = if a % 3 = 0 then 0 else if a % 3 = 1 then 1 else -1 := by
  have hm : (a : ZMod 3) = ((a % 3 : ℕ) : ZMod 3) := by simp
  rw [hm]
  have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 3 <;> norm_num; decide

private def threeFactor (n : ℕ) : ℤ := if n % 3 = 0 then -2 else 1

private theorem neg_one_term (d b : ℕ) (hd : Odd d) :
    2 * periodicEval (-1) ((b : ℤ) - ((d + 1) / 2 : ℕ)) =
      threeFactor (d * b) * (quadraticChar (ZMod 3) d + quadraticChar (ZMod 3) b) := by
  have ho := Nat.odd_iff.mp hd
  have hhalf : 2 * ((d + 1) / 2) = d + 1 := by omega
  have hd6 : d % 6 < 6 := Nat.mod_lt _ (by decide)
  have hb3 : b % 3 < 3 := Nat.mod_lt _ (by decide)
  have hd3 : d % 3 = d % 6 % 3 := by omega
  rw [threeFactor, Nat.mul_mod, hd3]
  simp only [periodicEval, char_three_residue, hd3]
  norm_num only
  interval_cases hd' : d % 6 <;> interval_cases hb' : b % 3 <;>
    norm_num only [hd', hb', ho] <;> split_ifs <;> simp_all <;> omega

private theorem eval_neg_one_divisor_sum (n : ℕ) (hn : 1 ≤ n) :
    (kasselReutenauerPoly n).eval (-1) =
      threeFactor n * ∑ d ∈ n.divisors, quadraticChar (ZMod 3) d := by
  have hb := odd_divisor_balance (fun d => quadraticChar (ZMod 3) d) (-1) (by
    intro d
    rw [Nat.cast_mul, map_mul]
    have htwo : quadraticChar (ZMod 3) (2 : ZMod 3) = -1 := by decide
    norm_num only [Nat.cast_ofNat, htwo]) n
  have heval : 2 * (kasselReutenauerPoly n).eval (-1) =
      threeFactor n * ∑ d ∈ n.divisors.filter Odd,
        (quadraticChar (ZMod 3) d + quadraticChar (ZMod 3) (n / d : ℕ)) := by
    rw [eval_odd_sum (-1) n hn, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [signed_eval_periodic (-1) (by simp), neg_one_term d (n / d) (Finset.mem_filter.mp hd).2,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)]
  simp only [neg_one_mul, sub_neg_eq_add] at hb
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  linear_combination heval + threeFactor n * hb

private theorem threeFactor_mul (m n : ℕ) (hmn : m.Coprime n) :
    threeFactor (m * n) = threeFactor m * threeFactor n := by
  have hnot : ¬ (m % 3 = 0 ∧ n % 3 = 0) := by
    rintro ⟨hm, hn⟩
    have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero hn)
    rw [hmn.gcd_eq_one] at hd
    norm_num at hd
  rw [threeFactor, Nat.mul_mod]
  unfold threeFactor
  have hm : m % 3 < 3 := Nat.mod_lt _ (by decide)
  have hn : n % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases hm' : m % 3 <;> interval_cases hn' : n % 3 <;> simp_all

private theorem abs_character_sum_mul (q : ℕ) [Nontrivial (ZMod q)]
    (χ : MulChar (ZMod q) ℤ)
    (m n : ℕ) (hmn : m.Coprime n) :
    |∑ d ∈ (m * n).divisors, χ d| =
      |∑ d ∈ m.divisors, χ d| * |∑ d ∈ n.divisors, χ d| := by
  have hs := coprime_character_sum q χ m n hmn
  rw [hs, abs_mul]

/-- **Integers at which $|\bar P_n|$ is multiplicative.** Let $\bar P_n$ be the
Kassel–Reutenauer polynomial and let $N$ be an integer. Then
$|\bar P_{mn}(N)| = |\bar P_m(N)|\,|\bar P_n(N)|$ for all coprime positive integers $m$ and $n$
if and only if $N \in \{-2, -1, 0, 2\}$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 2.5
(`jis-2026-26.4.4-prop-5`). -/
public theorem kasselReutenauerPoly_abs_eval_multiplicative_iff (N : ℤ) :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m.Coprime n →
        |(kasselReutenauerPoly (m * n)).eval N| =
          |(kasselReutenauerPoly m).eval N| * |(kasselReutenauerPoly n).eval N|) ↔
      N = -2 ∨ N = -1 ∨ N = 0 ∨ N = 2
    := by
  constructor
  · exact necessary_values N
  · rintro (rfl | rfl | rfl | rfl) m n hm hn hmn
    · have : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide)
      rw [abs_eval_neg_two (m * n) (Nat.mul_pos hm hn),
        abs_eval_neg_two m hm, abs_eval_neg_two n hn]
      exact abs_character_sum_mul 4 ZMod.χ₄ m n hmn
    · rw [eval_neg_one_divisor_sum (m * n) (Nat.mul_pos hm hn),
        eval_neg_one_divisor_sum m hm, eval_neg_one_divisor_sum n hn,
        threeFactor_mul m n hmn]
      have hs := coprime_character_sum 3 (quadraticChar (ZMod 3)) m n hmn
      rw [hs]
      simp only [abs_mul]
      ring
    · have : Nontrivial (ZMod 8) := ZMod.nontrivial_iff.mpr (by decide)
      rw [abs_eval_zero (m * n) (Nat.mul_pos hm hn), abs_eval_zero m hm, abs_eval_zero n hn]
      exact abs_character_sum_mul 8 ZMod.χ₈' m n hmn
    · rw [eval_two_divisor_sum (m * n) (Nat.mul_pos hm hn),
        eval_two_divisor_sum m hm, eval_two_divisor_sum n hn]
      have hs := congrArg (fun k : ℕ => (k : ℤ))
        ((ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hmn)
      simp only [ArithmeticFunction.sigma_one_apply, Nat.cast_mul, Nat.cast_sum] at hs
      rw [hs, abs_mul]

end MetaMathlibExt
