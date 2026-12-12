/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import MathlibExt.LinearAlgebra.Lagrange.InterpolationError

/-! # Tests for the real Lagrange interpolation error bound -/

open Polynomial
open scoped BigOperators ContDiff

private lemma mem_unit_interval_of_mem_pair {z : ℝ} (hz : z ∈ ({0, 1} : Finset ℝ)) :
    z ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact ⟨le_rfl, zero_le_one⟩
  · rw [Finset.mem_singleton.mp hz]
    exact ⟨zero_le_one, le_rfl⟩

private lemma second_derivative_square (z : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => t ^ 2) z = 2 := by
  norm_num [iteratedDeriv_pow]

-- At both endpoints the node factor forces the error to vanish.
example {x : ℝ} (hx : x ∈ ({0, 1} : Finset ℝ)) :
    (Lagrange.interpolate ({0, 1} : Finset ℝ) id (fun t : ℝ => t ^ 2)).eval x = x ^ 2 := by
  classical
  have hbound := Lagrange.abs_sub_interpolate_le (fun t : ℝ => t ^ 2) (contDiff_id.pow 2)
    {0, 1} x 0 1 2 (fun _ => mem_unit_interval_of_mem_pair)
    (mem_unit_interval_of_mem_pair hx) (by norm_num) (by
      intro z _
      have hcard : ({0, 1} : Finset ℝ).card = 2 := by norm_num
      rw [hcard, second_derivative_square]
      norm_num)
  have hprod : (∏ z ∈ ({0, 1} : Finset ℝ), |x - z|) = 0 :=
    Finset.prod_eq_zero hx (by simp)
  rw [hprod, mul_zero] at hbound
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))).symm

-- A degree-one polynomial is exact also at an interior point outside the node set.
example : (Lagrange.interpolate ({0, 1} : Finset ℝ) id id).eval (1 / 2) = 1 / 2 := by
  have hbound := Lagrange.abs_sub_interpolate_le id contDiff_id {0, 1} (1 / 2) 0 1 0
    (fun _ => mem_unit_interval_of_mem_pair) (by constructor <;> norm_num) le_rfl (by
      intro z _
      have hcard : ({0, 1} : Finset ℝ).card = 2 := by norm_num
      rw [hcard, iteratedDeriv_id]
      norm_num)
  rw [zero_div, zero_mul] at hbound
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))).symm

-- On the same nodes x² interpolates to X, so the midpoint error is exactly 1/4.
example :
    let s : Finset ℝ := {0, 1}
    let f : ℝ → ℝ := fun t => t ^ 2
    let x : ℝ := 1 / 2
    let err := |f x - (Lagrange.interpolate s id f).eval x|
    let bound := 2 / (s.card.factorial : ℝ) * ∏ z ∈ s, |x - z|
    err = 1 / 4 ∧ err ≤ bound ∧ bound = 1 / 4 := by
  dsimp only
  have hcard : ({0, 1} : Finset ℝ).card = 2 := by norm_num
  have hpoly : (X : ℝ[X]) = Lagrange.interpolate ({0, 1} : Finset ℝ) id (fun t => t ^ 2) := by
    apply Lagrange.eq_interpolate_of_eval_eq (fun t : ℝ => t ^ 2) Function.injective_id.injOn
    · rw [hcard, degree_X]
      norm_num
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · norm_num
      · rw [Finset.mem_singleton.mp hi]
        norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [← hpoly, eval_X]
    norm_num
  · exact Lagrange.abs_sub_interpolate_le (fun t : ℝ => t ^ 2) (contDiff_id.pow 2)
      {0, 1} (1 / 2) 0 1 2 (fun _ => mem_unit_interval_of_mem_pair)
      (by constructor <;> norm_num) (by norm_num) (by
        intro z _
        rw [hcard, second_derivative_square]
        norm_num)
  · rw [hcard, Finset.prod_pair (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num

-- Inserting a repeated real node cannot increase the derivative order.
example : (insert (0 : ℝ) ({0} : Finset ℝ)).card = 1 := by simp

-- Empty nodes are allowed. The interpolant is zero and the order-zero bound is tight.
example : |(3 : ℝ) - (Lagrange.interpolate ∅ id (fun _ : ℝ => 3)).eval 0| ≤ 3 := by
  have h := Lagrange.abs_sub_interpolate_le (fun _ : ℝ => 3) contDiff_const ∅ 0 0 0 3
    (by simp) ⟨le_rfl, le_rfl⟩ (by norm_num) (by intro z _; norm_num)
  simpa only [Lagrange.interpolate_empty, Finset.card_empty, Nat.factorial_zero, Nat.cast_one,
    div_one, Finset.prod_empty, mul_one] using h
