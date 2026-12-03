/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.LinearAlgebra.Lagrange

/-! # The nodal polynomial of the Chebyshev extrema -/

open Finset Real

namespace Polynomial.Chebyshev

/-- A scalar multiple of the nodal polynomial at the extrema of `T_n`, for `n ≥ 1`. -/
public noncomputable def extremaNodal (n : ℕ) : ℝ[X] :=
  (X ^ 2 - 1) * derivative (T ℝ (n : ℤ))

/-- The Chebyshev-extrema nodal polynomial in angular coordinates. -/
public theorem eval_extremaNodal_cos (n : ℕ) (θ : ℝ) :
    (extremaNodal n).eval (cos θ) = -(n : ℝ) * sin θ * sin ((n : ℝ) * θ) := by
  have hU := U_real_cos θ ((n : ℤ) - 1)
  push_cast at hU
  rw [sub_add_cancel] at hU
  unfold extremaNodal
  rw [T_derivative_eq_U]
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, Int.cast_natCast, eval_natCast]
  rw [show cos θ ^ 2 - 1 = -(sin θ) ^ 2 by linarith [sin_sq_add_cos_sq θ], ← hU]
  ring

private theorem eval_extremaNodal_node {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (extremaNodal n).eval (node n j) = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [node, eval_extremaNodal_cos,
    show (n : ℝ) * ((j : ℝ) * π / n) = j * π by field_simp, sin_nat_mul_pi, mul_zero]

/-- Dividing `extremaNodal n` by its leading coefficient gives the monic nodal polynomial
of the `n + 1` Chebyshev extrema. -/
public theorem extremaNodal_eq {n : ℕ} (hn : 1 ≤ n) :
    extremaNodal n = Polynomial.C ((n : ℝ) * 2 ^ (n - 1)) *
      Lagrange.nodal (range (n + 1)) (node n) := by
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hcoeff : 0 < (n : ℝ) * 2 ^ (n - 1) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hfactor : extremaNodal n = (X ^ 2 - 1) * (Polynomial.C (n : ℝ) * U ℝ (n - 1 : ℕ)) := by
    rw [extremaNodal, T_derivative_eq_U, Int.cast_natCast, C_eq_natCast, hcast]
  have hX : (X ^ 2 - 1 : ℝ[X]).Monic := monic_X_pow_sub_one (by decide)
  have hU : U ℝ (n - 1 : ℕ) ≠ 0 := U_ne_zero ℝ _ (by omega)
  have hc : (n : ℝ) ≠ 0 := left_ne_zero_of_mul hcoeff.ne'
  have hdeg : (extremaNodal n).natDegree = n + 1 := by
    rw [hfactor, natDegree_mul hX.ne_zero (mul_ne_zero (C_ne_zero.mpr hc) hU),
      natDegree_C_mul hc, natDegree_U_natCast, show (X ^ 2 - 1 : ℝ[X]).natDegree = 2 by
        simpa using natDegree_X_pow_sub_C (n := 2) (1 : ℝ)]
    omega
  have hdvd : Lagrange.nodal (range (n + 1)) (node n) ∣ extremaNodal n := by
    rw [Lagrange.nodal_eq]
    apply prod_dvd_of_coprime
    · intro i hi j hj h
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr ((strictAntiOn_node n).injOn.ne (by exact hi) (by exact hj) h)))
    · intro i _
      exact dvd_iff_isRoot.mpr (eval_extremaNodal_node hn i)
  symm
  apply eq_of_dvd_of_natDegree_le_of_leadingCoeff
  · have hu : IsUnit (Polynomial.C ((n : ℝ) * 2 ^ (n - 1))) :=
      (isUnit_iff_ne_zero.mpr hcoeff.ne').map Polynomial.C
    simpa only [one_mul] using
      mul_dvd_mul (hu.dvd : Polynomial.C ((n : ℝ) * 2 ^ (n - 1)) ∣ 1) hdvd
  · rw [natDegree_C_mul hcoeff.ne', Lagrange.natDegree_nodal, card_range, hdeg]
  · simp [hfactor, leadingCoeff_mul, hX.leadingCoeff, Lagrange.nodal_monic.leadingCoeff,
      leadingCoeff_U_natCast]

private theorem cheb_ode_eval (n : ℕ) (x : ℝ) :
    (1 - x ^ 2) * ((T ℝ (n : ℤ)).derivative.derivative.eval x) =
      x * (T ℝ (n : ℤ)).derivative.eval x - (n : ℝ) ^ 2 * (T ℝ (n : ℤ)).eval x := by
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, eval_mul, eval_sub,
    eval_one, eval_pow, eval_X, Int.cast_natCast, eval_natCast] using
    congrArg (eval x) (one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (n : ℤ))

private theorem eval_derivative_extremaNodal (n : ℕ) (x : ℝ) :
    (extremaNodal n).derivative.eval x =
      (n : ℝ) ^ 2 * (T ℝ (n : ℤ)).eval x + x * (T ℝ (n : ℤ)).derivative.eval x := by
  simp only [extremaNodal, derivative_mul, derivative_sub, derivative_one, sub_zero,
    derivative_pow, derivative_X, mul_one]
  norm_num
  linarith only [cheb_ode_eval n x]

/-- The signed derivative at the Chebyshev extrema is `(-1)^j * n^2` at an interior node
and twice that at an endpoint. -/
public theorem eval_derivative_extremaNodal_node {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    (extremaNodal n).derivative.eval (node n j) =
      (if j = 0 ∨ j = n then 2 else 1) * (n : ℝ) ^ 2 * (-1 : ℝ) ^ j := by
  let x := node n j
  let p := T ℝ (n : ℤ)
  have ht : p.eval x = (-1 : ℝ) ^ j := eval_T_real_node (mem_Iic.mpr hj)
  rw [eval_derivative_extremaNodal]
  change (n : ℝ) ^ 2 * p.eval x + x * p.derivative.eval x = _
  by_cases h : j = 0 ∨ j = n
  · have hx : x ^ 2 = 1 := by
      rcases h with h | h
      · simp [x, h, node_eq_one]
      · simp [x, h, node_eq_neg_one (by omega : n ≠ 0)]
    have hode := cheb_ode_eval n x
    change (1 - x ^ 2) * p.derivative.derivative.eval x =
      x * p.derivative.eval x - (n : ℝ) ^ 2 * p.eval x at hode
    rw [hx, sub_self, zero_mul] at hode
    rw [ite_eq_left h, ← ht]
    linarith only [hode]
  · have hxl : -1 < x := by
      rw [← node_eq_neg_one (by omega : n ≠ 0)]
      exact node_lt le_rfl (by omega : j < n)
    have hxr : x < 1 := by
      rw [← node_eq_one (n := n)]
      exact node_lt hj (by omega : 0 < j)
    have hxx : x ^ 2 - 1 ≠ 0 := by
      have hh := mul_pos (show 0 < x + 1 by linarith) (show 0 < 1 - x by linarith)
      exact ne_of_lt (by nlinarith : x ^ 2 - 1 < 0)
    have hz := eval_extremaNodal_node hn j
    simp only [extremaNodal, eval_mul, eval_sub, eval_one, eval_pow, eval_X] at hz
    change (x ^ 2 - 1) * p.derivative.eval x = 0 at hz
    rw [ite_eq_right h, (mul_eq_zero.mp hz).resolve_left hxx, mul_zero, add_zero, ht, one_mul]

end Polynomial.Chebyshev
