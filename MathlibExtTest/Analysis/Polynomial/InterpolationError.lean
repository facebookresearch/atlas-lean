/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Polynomial.InterpolationError
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Set Polynomial

namespace MathlibExtTest.Analysis.Polynomial

open MathlibExt.Analysis.Numerical

private def reversedNodes (i : Fin 2) : ℝ := if i = 0 then 1 else 0

private theorem reversedNodes_injective : Function.Injective reversedNodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [reversedNodes] at hij <;> rfl

private theorem squareSecond (x : ℝ) : iteratedDeriv 2 (fun t : ℝ => t ^ 2) x = 2 := by
  have h : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
    funext z
    simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] using
      (hasDerivAt_pow 2 z).deriv
  change iteratedDeriv (1 + 1) (fun t : ℝ => t ^ 2) x = 2
  rw [iteratedDeriv_succ', h]
  change iteratedDeriv (0 + 1) (fun t : ℝ => 2 * t) x = 2
  rw [iteratedDeriv_succ', iteratedDeriv_zero]
  simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (2 : ℝ)).deriv

-- The linear interpolant of x² at the reversed endpoints [1, 0] is X.
-- The error at 1/2 is negative; the second derivative is 2 and the nodal product is −1/4.
example : (1 / 2 : ℝ) ^ 2 - (X : ℝ[X]).eval (1 / 2) = -(1 / 4) := by
  have hx : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hfn : ContDiffOn ℝ (2 : ℕ) (fun t : ℝ => t ^ 2) (Icc 0 1) :=
    (contDiff_id.pow 2).contDiffOn
  have hi (i : Fin 2) : reversedNodes i ∈ Icc (0 : ℝ) 1 := by
    fin_cases i <;> norm_num [reversedNodes]
  have he (i : Fin 2) : (X : ℝ[X]).eval (reversedNodes i) = reversedNodes i ^ 2 := by
    fin_cases i <;> norm_num [reversedNodes]
  obtain ⟨ξ, _, hr⟩ := exists_interpolation_error_eq (n := 1) (by norm_num : (0 : ℝ) < 1)
    hfn X (by simp) reversedNodes reversedNodes_injective hi he hx
  have hsecond : iteratedDeriv (1 + 1) (fun t : ℝ => t ^ 2) ξ = 2 := squareSecond ξ
  rw [hsecond] at hr
  calc
    _ = (2 / ((1 + 1 : ℕ).factorial : ℝ)) *
        ∏ i : Fin 2, ((1 / 2 : ℝ) - reversedNodes i) := hr
    _ = -(1 / 4) := by norm_num [Fin.prod_univ_two, reversedNodes, Nat.factorial_succ]

-- The same independently computed error holds for the canonical Lagrange interpolant.
example : (1 / 2 : ℝ) ^ 2 - Lagrange.evalInterpolant reversedNodes (fun t => t ^ 2) (1 / 2) =
    -(1 / 4) := by
  have hf : ContDiffOn ℝ (2 : ℕ) (fun t : ℝ => t ^ 2) (Icc 0 1) :=
    (contDiff_id.pow 2).contDiffOn
  have hi (i : Fin 2) : reversedNodes i ∈ Icc (0 : ℝ) 1 := by
    fin_cases i <;> norm_num [reversedNodes]
  obtain ⟨ξ, _, hr⟩ := exists_lagrange_interpolation_error_eq (n := 1)
    (by norm_num : (0 : ℝ) < 1) hf reversedNodes reversedNodes_injective hi
    (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
  rw [show iteratedDeriv (1 + 1) (fun t : ℝ => t ^ 2) ξ = 2 from squareSecond ξ] at hr
  calc
    _ = (2 / ((1 + 1 : ℕ).factorial : ℝ)) *
        ∏ i : Fin 2, ((1 / 2 : ℝ) - reversedNodes i) := hr
    _ = -(1 / 4) := by norm_num [Fin.prod_univ_two, reversedNodes, Nat.factorial_succ]

-- At an interpolation node on the boundary an interior witness still exists.
example : ∃ ξ ∈ Ioo (0 : ℝ) 1, (1 : ℝ) - (C 1 : ℝ[X]).eval 1 =
    iteratedDeriv 1 (fun t : ℝ => t) ξ * (1 - 1) := by
  have hf : ContDiffOn ℝ (1 : ℕ) (fun t : ℝ => t) (Icc 0 1) := contDiff_id.contDiffOn
  have hinj : Function.Injective (fun _ : Fin 1 => (1 : ℝ)) :=
    fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨ξ, hξ, _⟩ := exists_interpolation_error_eq (n := 0) (by norm_num : (0 : ℝ) < 1)
    hf (C 1) (by simp) (fun _ => (1 : ℝ)) hinj (fun _ => by norm_num)
    (fun _ => by simp) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  exact ⟨ξ, hξ, by simp⟩

end MathlibExtTest.Analysis.Polynomial
