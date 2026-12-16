/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesFibLucasAddEqCompositionSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

/-!
# Tests of Fibonacci and Lucas translates as composition sums

Specializations of `fib_lucas_add_eq_composition_sum`: the values $F_3 = 2$ and $F_5 = 5$
from the $m = 1$, $\lambda = 1$ and $m = 3$, $\lambda = -1$ instances at $n = 2$, the
values $L_5 = 11$ and $L_4 = 7$ from the $m = 3$, $\rho = I\sqrt 5$ and $m = 2$,
$\rho = \sqrt 5$ instances at $n = 2$, the $m = 0$, $\rho = \sqrt 5$ Lucas corollary,
and the $m = 2$, $\lambda = I$ Fibonacci corollary.
-/

namespace MathlibExtTest.NumberTheory.DeterminantalRecurrentSequencesFibLucasAddEqCompositionSum

-- Composition sums over the two compositions `[2]` and `[1, 1]` of 2.
private lemma sum_comp_two (D a x : ℂ) :
    (∑ c : Composition 2, x ^ (2 - c.length) * ∏ i : Fin c.length, (D * (c.blocksFun i : ℂ) + a)) =
      x * (2 * D + a) + (D + a) ^ 2 := by
  have hab : Composition.single 2 (by decide) ≠ Composition.ones 2 := by
    intro h
    have hlen := congrArg Composition.length h
    simp [Composition.single_length, Composition.ones_length] at hlen
  have hanb : Composition.single 2 (by decide) ∉
      ({Composition.ones 2} : Finset (Composition 2)) := by
    simpa using hab
  have hu : (Finset.univ : Finset (Composition 2)) =
      {Composition.single 2 (by decide), Composition.ones 2} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    change ({Composition.single 2 (by decide), Composition.ones 2} :
      Finset (Composition 2)).card ≤ Fintype.card (Composition 2)
    rw [Finset.card_insert_of_notMem hanb]
    simp [composition_card]
  have prod_single : (∏ i : Fin (Composition.single 2 (by decide)).length,
      (D * ((Composition.single 2 (by decide)).blocksFun i : ℂ) + a)) = D * 2 + a := by
    simp_rw [Composition.single_blocksFun]
    have hcard : (Finset.univ :
        Finset (Fin (Composition.single 2 (by decide)).length)).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fin, Composition.single_length]
    rw [Finset.prod_const, hcard, pow_one]
    simp only [Nat.cast_ofNat]
  have prod_ones : (∏ i : Fin (Composition.ones 2).length,
      (D * ((Composition.ones 2).blocksFun i : ℂ) + a)) = (D + a) ^ 2 := by
    simp_rw [Composition.ones_blocksFun]
    have hcard : (Finset.univ : Finset (Fin (Composition.ones 2).length)).card = 2 := by
      rw [Finset.card_univ, Fintype.card_fin, Composition.ones_length]
    rw [Finset.prod_const, hcard]
    simp only [Nat.cast_one, mul_one]
  rw [hu, Finset.sum_insert hanb, Finset.sum_singleton, prod_single, prod_ones,
    Composition.single_length, Composition.ones_length, show (2 : ℕ) - 1 = 1 from rfl,
    show (2 : ℕ) - 2 = 0 from rfl, pow_one, pow_zero, one_mul]
  ring

-- The value $F_3 = 2$ from the $m = 1$, $\lambda = 1$ instance at $n = 2$.
example : (Nat.fib 3 : ℂ) = 2 := by
  have h := (MetaMathlibExt.fib_lucas_add_eq_composition_sum 1 2 (by decide)).1 1 (by norm_num)
    (fun _ => rfl)
  have e1 : MetaMathlibExt.lucasNumber (1 + 1) = 3 := by decide
  have e2 : Nat.fib (1 + 1) = 1 := by decide
  have e3 : Nat.fib 1 = 1 := by decide
  rw [e1, e2, e3, sum_comp_two] at h
  norm_num at h
  exact h

-- The value $F_5 = 5$ from the $m = 3$, $\lambda = -1$ instance at $n = 2$.
example : (Nat.fib 5 : ℂ) = 5 := by
  have h := (MetaMathlibExt.fib_lucas_add_eq_composition_sum 3 2 (by decide)).1 (-1) (by norm_num)
    (fun hm => absurd hm (by decide))
  have e1 : MetaMathlibExt.lucasNumber (3 + 1) = 7 := by decide
  have e2 : Nat.fib (3 + 1) = 3 := by decide
  have e3 : Nat.fib 3 = 2 := by decide
  rw [e1, e2, e3, sum_comp_two] at h
  norm_num at h
  exact h

-- The $m = 0$, $\rho = \sqrt 5$ Lucas corollary.
example (n : ℕ) (hn : 1 ≤ n) :
    (MetaMathlibExt.lucasNumber n : ℂ) =
      ((5 : ℂ) + 2 * ((Real.sqrt 5 : ℝ) : ℂ)) ^ (n - 1) /
        (((2 : ℂ) + ((Real.sqrt 5 : ℝ) : ℂ)) ^ n) *
        ∑ c : Composition n,
          (-((2 : ℂ) + ((Real.sqrt 5 : ℝ) : ℂ)) ^ 2 /
            ((5 : ℂ) + 2 * ((Real.sqrt 5 : ℝ) : ℂ))) ^ (n - c.length) *
          ∏ j : Fin c.length, (((Real.sqrt 5 : ℝ) : ℂ) * (c.blocksFun j : ℂ) + 2) := by
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num)
  have h := (MetaMathlibExt.fib_lucas_add_eq_composition_sum 0 n hn).2 ((Real.sqrt 5 : ℝ) : ℂ)
    (by norm_num [h5])
  have e2 : MetaMathlibExt.lucasNumber (0 + 2) = 3 := by decide
  have e0 : MetaMathlibExt.lucasNumber 0 = 2 := by decide
  have e1 : MetaMathlibExt.lucasNumber (0 + 1) = 1 := by decide
  rw [e2, e0, e1] at h
  simp only [Nat.cast_ofNat, Nat.cast_one, one_zpow, one_mul] at h
  have hA : (3 : ℂ) + 2 = 5 := by norm_num
  rw [hA] at h
  exact h

-- The value $L_5 = 11$ from the $m = 3$, $\rho = I\sqrt 5$ instance at $n = 2$.
example : (MetaMathlibExt.lucasNumber 5 : ℂ) = 11 := by
  have hsqrt : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num)
  have hI : (Complex.I : ℂ) ^ 2 = -1 := by
    rw [pow_two, Complex.I_mul_I]
  set rho : ℂ := Complex.I * ((Real.sqrt 5 : ℝ) : ℂ) with hrho
  have hrho2 : rho ^ 2 = 5 * (-1 : ℂ) ^ 3 := by
    rw [hrho, mul_pow, hI, hsqrt]
    norm_num
  have h := (MetaMathlibExt.fib_lucas_add_eq_composition_sum 3 2 (by decide)).2 rho hrho2
  have e5 : MetaMathlibExt.lucasNumber (3 + 2) = 11 := by decide
  have e4 : MetaMathlibExt.lucasNumber (3 + 1) = 7 := by decide
  have e3 : MetaMathlibExt.lucasNumber 3 = 4 := by decide
  conv at h =>
    rhs
    rw [e5]
  rw [e4, e3, sum_comp_two] at h
  have e21 : (2 : ℕ) - 1 = 1 := rfl
  have ez : (2 : ℤ) - 2 = 0 := by norm_num
  simp only [e21, pow_one, Nat.cast_ofNat] at h
  simp only [ez, zpow_zero, one_mul] at h
  have hB : (4 : ℂ) + rho ≠ 0 := by
    intro hz
    have h4 : rho = -4 := by linear_combination hz
    have h16 : rho ^ 2 = 16 := by rw [h4]; norm_num
    rw [hrho2] at h16
    norm_num at h16
  have hA : (11 : ℂ) + 4 + 2 * rho ≠ 0 := by
    intro hz
    have h15 : rho = -15 / 2 := by linear_combination hz / 2
    have h225 : rho ^ 2 = (-15 / 2) ^ 2 := by rw [h15]
    rw [hrho2] at h225
    norm_num at h225
  change (MetaMathlibExt.lucasNumber (2 + 3) : ℂ) = 11
  rw [h]
  field_simp [hB, hA]
  ring

-- The value $L_4 = 7$ from the $m = 2$, $\rho = \sqrt 5$ instance at $n = 2$.
example : (MetaMathlibExt.lucasNumber 4 : ℂ) = 7 := by
  have hsqrt : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num)
  set rho : ℂ := ((Real.sqrt 5 : ℝ) : ℂ) with hrho
  have hrho2 : rho ^ 2 = 5 * (-1 : ℂ) ^ 2 := by
    rw [hrho, hsqrt]
    norm_num
  have h := (MetaMathlibExt.fib_lucas_add_eq_composition_sum 2 2 (by decide)).2 rho hrho2
  have e4 : MetaMathlibExt.lucasNumber (2 + 2) = 7 := by decide
  have e3 : MetaMathlibExt.lucasNumber (2 + 1) = 4 := by decide
  have e2 : MetaMathlibExt.lucasNumber 2 = 3 := by decide
  conv at h =>
    rhs
    rw [e4]
  rw [e3, e2, sum_comp_two] at h
  have e21 : (2 : ℕ) - 1 = 1 := rfl
  have ez : (2 : ℤ) - 2 = 0 := by norm_num
  simp only [e21, pow_one, Nat.cast_ofNat] at h
  simp only [ez, zpow_zero, one_mul] at h
  have hB : (3 : ℂ) + rho ≠ 0 := by
    intro hz
    have h3 : rho = -3 := by linear_combination hz
    have h9 : rho ^ 2 = 9 := by rw [h3]; norm_num
    rw [hrho2] at h9
    norm_num at h9
  have hA : (7 : ℂ) + 3 + 2 * rho ≠ 0 := by
    intro hz
    have h5 : rho = -5 := by linear_combination hz / 2
    have h25 : rho ^ 2 = (-5) ^ 2 := by rw [h5]
    rw [hrho2] at h25
    norm_num at h25
  change (MetaMathlibExt.lucasNumber (2 + 2) : ℂ) = 7
  rw [h]
  field_simp [hB, hA]
  ring

-- The $m = 2$, $\lambda = I$ Fibonacci corollary.
example (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (n + 2) : ℂ) =
      ((4 : ℂ) + 2 * Complex.I) ^ (n - 1) / ((2 : ℂ) ^ ((n : ℤ) - 2) * ((1 : ℂ) + Complex.I) ^ n) *
        ∑ c : Composition n,
          (-((1 : ℂ) + Complex.I) ^ 2 / ((4 : ℂ) + 2 * Complex.I)) ^ (n - c.length) *
          ∏ j : Fin c.length, (Complex.I * (c.blocksFun j : ℂ) + 1) := by
  have hI : (Complex.I : ℂ) ^ 2 = (-1 : ℂ) ^ (2 + 1) := by
    rw [pow_two, Complex.I_mul_I]
    norm_num
  have h := (MetaMathlibExt.fib_lucas_add_eq_composition_sum 2 n hn).1 _ hI
    (fun hm => absurd hm (by decide))
  have e1 : MetaMathlibExt.lucasNumber (2 + 1) = 4 := by decide
  have e2 : Nat.fib (2 + 1) = 2 := by decide
  have e3 : Nat.fib 2 = 1 := by decide
  rw [e1, e2, e3] at h
  simp only [Nat.cast_ofNat, Nat.cast_one] at h
  exact h

end MathlibExtTest.NumberTheory.DeterminantalRecurrentSequencesFibLucasAddEqCompositionSum
