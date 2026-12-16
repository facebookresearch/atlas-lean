/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.FibonacciPolynomialGeneratingFunctionValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for `FibonacciPolynomialGeneratingFunctionValues` -/

namespace MathlibExtTest.NumberTheory.Recurrences.FibonacciPolynomialGeneratingFunctionValues

open MetaMathlibExt Polynomial

local notation "𝔽[" a ", " b "]" =>
  generalizedFibonacciPolynomial 0 1 (C ((a : ℕ) : ℤ) * X) (C ((b : ℕ) : ℤ))

local notation "𝕃[" a ", " b "]" =>
  generalizedFibonacciPolynomial 2 (C ((a : ℕ) : ℤ) * X) (C ((a : ℕ) : ℤ) * X) (C ((b : ℕ) : ℤ))

local notation:max "ι" p:max => algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.map (Int.castRingHom ℚ) p)

-- Positive tests for `fibonacciPolyGenFun_mem_intPoly_iff` (`a = 4, b = 2`).
example :
    ∃ P : ℤ[X], (-2 * RatFunc.X) /
      (1 - (4 : RatFunc ℚ) * RatFunc.X * (-2 * RatFunc.X) -
        (2 : RatFunc ℚ) * (-2 * RatFunc.X) ^ 2) = ι P := by
  apply (fibonacciPolyGenFun_mem_intPoly_iff (a := 4) (b := 2)
    (by decide) (by decide) (by decide) (-2 * RatFunc.X)).2
  refine Or.inr ⟨1, by decide, ?_⟩
  have hF2 : 𝔽[4, 2] 2 = C (4 : ℤ) * X := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, generalizedFibonacciPolynomial_add_two,
      generalizedFibonacciPolynomial_zero, generalizedFibonacciPolynomial_one]
    simp
  have hF1 : 𝔽[4, 2] 1 = 1 := generalizedFibonacciPolynomial_one ..
  have h1 : (ι (1 : ℤ[X]) : RatFunc ℚ) = 1 := by rw [Polynomial.map_one, map_one]
  have h4 : (ι (C (4 : ℤ) * X) : RatFunc ℚ) = 4 * RatFunc.X := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_intCast, Int.cast_ofNat,
      map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_ofNat, RatFunc.algebraMap_X]
  have h2 : ((2 : ℕ) : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  change -2 * RatFunc.X = -ι (𝔽[4, 2] 2) / (((2 : ℕ) : RatFunc ℚ) * ι (𝔽[4, 2] 1))
  rw [hF2, hF1, h1, mul_one, eq_div_iff h2, h4]
  ring

example :
    (∃ i : ℕ, (-2 * RatFunc.X) = ι (𝔽[4, 2] i) / ι (𝔽[4, 2] (i + 1))) ∨
      ∃ i : ℕ, 0 < i ∧
        (-2 * RatFunc.X) = -ι (𝔽[4, 2] (i + 1)) / ((2 : RatFunc ℚ) * ι (𝔽[4, 2] i)) := by
  apply (fibonacciPolyGenFun_mem_intPoly_iff (a := 4) (b := 2)
    (by decide) (by decide) (by decide) (-2 * RatFunc.X)).1
  refine ⟨-2 * X, ?_⟩
  simp only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.map_X,
    map_mul, map_neg, map_ofNat, RatFunc.algebraMap_X]
  have hden : 1 - ((4 : ℕ) : RatFunc ℚ) * RatFunc.X * (-2 * RatFunc.X) -
      ((2 : ℕ) : RatFunc ℚ) * (-2 * RatFunc.X) ^ 2 = 1 := by ring
  rw [hden, div_one]

-- Negative test for `fibonacciPolyGenFun_mem_intPoly_iff`: `q = 1` does not yield an integer poly.
example :
    ¬ ((∃ i : ℕ, (1 : RatFunc ℚ) = ι (𝔽[4, 2] i) / ι (𝔽[4, 2] (i + 1))) ∨
      ∃ i : ℕ, 0 < i ∧
        (1 : RatFunc ℚ) = -ι (𝔽[4, 2] (i + 1)) / ((2 : RatFunc ℚ) * ι (𝔽[4, 2] i))) := by
  intro h
  obtain ⟨P, hP⟩ := (fibonacciPolyGenFun_mem_intPoly_iff (a := 4) (b := 2)
    (by decide) (by decide) (by decide) 1).2 h
  have hden : 1 - ((4 : ℕ) : RatFunc ℚ) * RatFunc.X * 1 - ((2 : ℕ) : RatFunc ℚ) * 1 ^ 2 =
      -(4 * RatFunc.X + 1) := by ring
  rw [hden] at hP
  have hne : -(4 * RatFunc.X + 1 : RatFunc ℚ) ≠ 0 := by
    rw [← RatFunc.algebraMap_X]
    have hpoly : -(C (4 : ℚ) * X + 1) ≠ 0 := by
      intro h0
      have hc := congrArg (·.eval 0) h0
      simp only [eval_neg, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_zero] at hc
      norm_num at hc
    rw [show -(4 * algebraMap ℚ[X] (RatFunc ℚ) X + 1) =
      algebraMap ℚ[X] (RatFunc ℚ) (-(C (4 : ℚ) * X + 1)) by
      simp [map_neg, map_add, map_mul, RatFunc.algebraMap_C]]
    exact RatFunc.algebraMap_ne_zero hpoly
  have hq : algebraMap ℚ[X] (RatFunc ℚ) (-(C (4 : ℚ) * X + 1) * P.map (Int.castRingHom ℚ)) =
      algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    simp only [map_mul, map_neg, map_add, RatFunc.algebraMap_X, map_one, map_ofNat]
    rw [← hP, mul_one_div, div_self hne]
  have hpoly := RatFunc.algebraMap_injective ℚ hq
  have hev := congrArg (·.eval (-1 / 4)) hpoly
  simp only [eval_mul, eval_neg, eval_add, eval_C, eval_X, eval_one] at hev
  norm_num at hev

-- Positive tests for `lucasPolyGenFun_mem_intPoly_iff` (`a = 4, b = 2`).
example :
    ∃ P : ℤ[X], (2 - (4 : RatFunc ℚ) * RatFunc.X * (-RatFunc.X)) /
      (1 - (4 : RatFunc ℚ) * RatFunc.X * (-RatFunc.X) -
        (2 : RatFunc ℚ) * (-RatFunc.X) ^ 2) = ι P := by
  apply (lucasPolyGenFun_mem_intPoly_iff (a := 4) (b := 2)
    (by decide) (by decide) (by decide) (-RatFunc.X)).2
  refine Or.inl ⟨0, Or.inr (Or.inr ?_)⟩
  have h4 : (ι (C ((4 : ℕ) : ℤ) * X) : RatFunc ℚ) = 4 * RatFunc.X := by
    rw [Nat.cast_ofNat, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eq_intCast,
      Int.cast_ofNat, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_ofNat,
      RatFunc.algebraMap_X]
  have h2_int : (ι (2 : ℤ[X]) : RatFunc ℚ) = 2 := by rw [Polynomial.map_ofNat, map_ofNat]
  have hden2 : ((2 : ℕ) : RatFunc ℚ) * (2 : RatFunc ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by decide)) two_ne_zero
  change -RatFunc.X = -ι (𝕃[4, 2] 1) / (((2 : ℕ) : RatFunc ℚ) * ι (𝕃[4, 2] 0))
  rw [generalizedFibonacciPolynomial_one, generalizedFibonacciPolynomial_zero, h2_int,
    eq_div_iff hden2, h4]
  ring

-- Negative test for `lucasPolyGenFun_mem_intPoly_iff`: `q = 1` does not yield an integer poly.
example :
    ¬ ((∃ i : ℕ, (1 : RatFunc ℚ) = ι (𝔽[4, 2] i) / ι (𝔽[4, 2] (i + 1)) ∨
        (1 : RatFunc ℚ) = ι (𝕃[4, 2] i) / ι (𝕃[4, 2] (i + 1)) ∨
        (1 : RatFunc ℚ) = -ι (𝕃[4, 2] (i + 1)) / ((2 : RatFunc ℚ) * ι (𝕃[4, 2] i))) ∨
      ∃ i : ℕ, 0 < i ∧
        (1 : RatFunc ℚ) = -ι (𝔽[4, 2] (i + 1)) / ((2 : RatFunc ℚ) * ι (𝔽[4, 2] i))) := by
  intro h
  obtain ⟨P, hP⟩ := (lucasPolyGenFun_mem_intPoly_iff (a := 4) (b := 2)
    (by decide) (by decide) (by decide) 1).2 h
  have hden : 1 - ((4 : ℕ) : RatFunc ℚ) * RatFunc.X * 1 - ((2 : ℕ) : RatFunc ℚ) * 1 ^ 2 =
      -(4 * RatFunc.X + 1) := by ring
  rw [hden] at hP
  have hne : -(4 * RatFunc.X + 1 : RatFunc ℚ) ≠ 0 := by
    rw [← RatFunc.algebraMap_X]
    have hpoly : -(C (4 : ℚ) * X + 1) ≠ 0 := by
      intro h0
      have hc := congrArg (·.eval 0) h0
      simp only [eval_neg, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_zero] at hc
      norm_num at hc
    rw [show -(4 * algebraMap ℚ[X] (RatFunc ℚ) X + 1) =
      algebraMap ℚ[X] (RatFunc ℚ) (-(C (4 : ℚ) * X + 1)) by
      simp [map_neg, map_add, map_mul, RatFunc.algebraMap_C]]
    exact RatFunc.algebraMap_ne_zero hpoly
  have hq : algebraMap ℚ[X] (RatFunc ℚ) (-(C (4 : ℚ) * X + 1) * P.map (Int.castRingHom ℚ)) =
      algebraMap ℚ[X] (RatFunc ℚ) (2 - C (4 : ℚ) * X) := by
    simp only [map_mul, map_neg, map_add, map_sub, RatFunc.algebraMap_X, map_one, map_ofNat]
    rw [← hP, mul_div_cancel₀ _ hne]
    ring
  have hpoly := RatFunc.algebraMap_injective ℚ hq
  have hev := congrArg (·.eval (-1 / 4)) hpoly
  simp only [eval_mul, eval_neg, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_ofNat] at hev
  norm_num at hev

-- Positive tests for `lucasGenFun_eval_isInt_iff` (`a = 4, b = 2`).
example : ∃ n : ℤ, (2 - (4 : ℕ) * (-2 : ℚ)) / (1 - (4 : ℕ) * (-2 : ℚ) - (2 : ℕ) * (-2 : ℚ) ^ 2) =
    n := by
  apply (lucasGenFun_eval_isInt_iff (a := 4) (b := 2) (by decide) (by decide) (by decide) (-2)).2
  refine Or.inr ⟨1, by decide, ?_⟩
  change (-2 : ℚ) = -(((𝔽[4, 2] (0 + 2)).eval 1 : ℤ) : ℚ) /
    ((2 : ℕ) * (((𝔽[4, 2] 1).eval 1 : ℤ) : ℚ))
  norm_num [generalizedFibonacciPolynomial]

example :
    (∃ i : ℕ, (-1 : ℚ) = (((𝔽[4, 2] i).eval 1 : ℤ) : ℚ) /
        (((𝔽[4, 2] (i + 1)).eval 1 : ℤ) : ℚ) ∨
      (-1 : ℚ) = (((𝕃[4, 2] i).eval 1 : ℤ) : ℚ) /
        (((𝕃[4, 2] (i + 1)).eval 1 : ℤ) : ℚ) ∨
      (-1 : ℚ) = -(((𝕃[4, 2] (i + 1)).eval 1 : ℤ) : ℚ) /
        ((2 : ℕ) * (((𝕃[4, 2] i).eval 1 : ℤ) : ℚ))) ∨
      ∃ i : ℕ, 0 < i ∧
        (-1 : ℚ) = -(((𝔽[4, 2] (i + 1)).eval 1 : ℤ) : ℚ) /
          ((2 : ℕ) * (((𝔽[4, 2] i).eval 1 : ℤ) : ℚ)) := by
  have h := (lucasGenFun_eval_isInt_iff (a := 4) (b := 2)
    (by decide) (by decide) (by decide) (-1)).1 ⟨2, by norm_num⟩
  simpa using h

-- Negative test for `lucasGenFun_eval_isInt_iff`: `q = 1` gives `2 / 5 ∉ ℤ`.
example :
    ¬ ((∃ i : ℕ, (1 : ℚ) = (((𝔽[4, 2] i).eval 1 : ℤ) : ℚ) /
        (((𝔽[4, 2] (i + 1)).eval 1 : ℤ) : ℚ) ∨
      (1 : ℚ) = (((𝕃[4, 2] i).eval 1 : ℤ) : ℚ) /
        (((𝕃[4, 2] (i + 1)).eval 1 : ℤ) : ℚ) ∨
      (1 : ℚ) = -(((𝕃[4, 2] (i + 1)).eval 1 : ℤ) : ℚ) /
        ((2 : ℕ) * (((𝕃[4, 2] i).eval 1 : ℤ) : ℚ))) ∨
      ∃ i : ℕ, 0 < i ∧
        (1 : ℚ) = -(((𝔽[4, 2] (i + 1)).eval 1 : ℤ) : ℚ) /
          ((2 : ℕ) * (((𝔽[4, 2] i).eval 1 : ℤ) : ℚ))) := by
  intro h
  obtain ⟨n, hn⟩ := (lucasGenFun_eval_isInt_iff (a := 4) (b := 2)
    (by decide) (by decide) (by decide) 1).2 h
  norm_num at hn
  have he : (2 : ℤ) = n * 5 := by
    have hq := (div_eq_iff (by norm_num : (5 : ℚ) ≠ 0)).mp hn
    exact Int.cast_injective (α := ℚ) (by push_cast; exact hq)
  omega

end MathlibExtTest.NumberTheory.Recurrences.FibonacciPolynomialGeneratingFunctionValues
