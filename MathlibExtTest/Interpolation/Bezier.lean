/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Interpolation.Bezier
import Mathlib.Tactic.NormNum

/-!
# Bézier curve and de Casteljau tests

Checks of evaluation inside and outside the unit interval, the degree-zero curve, the
real-coefficient bridge `deCasteljau_real`, and the convex-hull failure outside the interval.
-/

open MathlibExt.Interpolation.Bezier

namespace MathlibExtTest.Interpolation.Bezier

#check curve
#check deCasteljau
#check deCasteljau_map
#check deCasteljau_real
#check curve_map
#check deCasteljau_eq_curve
#check curve_zero
#check curve_one
#check curve_mem_convexHull
#check curve_deCasteljau_left
#check curve_deCasteljau_right

/-- Quadratic test control points `(0, 0)`, `(1, 2)`, `(2, 0)`. -/
private def c : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 2)
  | 2 => (2, 0)
  | _ => 0

/-- Scalar test control sequence: `1` at index `1`, `0` elsewhere. -/
private def s : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => 0

example : deCasteljau (1 / 2 : ℝ) c 2 = (1, 1) := by
  show deCasteljau (1 / 2) c (1 + 1) = (1, 1)
  simp only [deCasteljau]
  show (1 - 1 / 2) • deCasteljau (1 / 2) c (0 + 1)
    + (1 / 2) • deCasteljau (1 / 2) (fun j => c (j + 1)) (0 + 1) = (1, 1)
  simp only [deCasteljau]
  show (1 - 1 / 2) • ((1 - 1 / 2) • ((0 : ℝ), (0 : ℝ)) + (1 / 2) • ((1 : ℝ), (2 : ℝ)))
    + (1 / 2) • ((1 - 1 / 2) • ((1 : ℝ), (2 : ℝ)) + (1 / 2) • ((2 : ℝ), (0 : ℝ)))
    = ((1 : ℝ), (1 : ℝ))
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> norm_num

example : curve 2 c (1 / 2 : ℝ) = (1, 1) := by
  show (∑ j ∈ Finset.range (1 + 1 + 1),
    (bernsteinPolynomial ℝ 2 j).eval (1 / 2) • c j) = (1, 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  show ((bernsteinPolynomial ℝ 2 0).eval (1 / 2) • c 0
    + (bernsteinPolynomial ℝ 2 1).eval (1 / 2) • c 1)
    + (bernsteinPolynomial ℝ 2 2).eval (1 / 2) • c 2 = (1, 1)
  simp only [c, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_natCast, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  norm_num [smul_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]

example : deCasteljau (1 / 2 : ℝ) c 2 = curve 2 c (1 / 2 : ℝ) :=
  deCasteljau_eq_curve _ _ _

example : curve 2 c (0 : ℝ) = (0, 0) := by
  rw [curve_zero]
  rfl

example : curve 2 c (1 : ℝ) = (2, 0) := by
  rw [curve_one]
  rfl

example : curve 2 (fun j => deCasteljau (1 / 2 : ℝ) c j) (1 / 2 : ℝ) =
    curve 2 c ((1 / 2 : ℝ) * (1 / 2)) :=
  curve_deCasteljau_left (1 / 2) (1 / 2) c 2

example : curve 2 (fun j => deCasteljau (1 / 2 : ℝ) (fun i => c (i + j)) (2 - j))
    (1 / 2 : ℝ) =
    curve 2 c ((1 / 2 : ℝ) + (1 - 1 / 2) * (1 / 2)) :=
  curve_deCasteljau_right (1 / 2) (1 / 2) c 2

example : deCasteljau (2 : ℝ) c 2 = (4, -8) := by
  show deCasteljau (2 : ℝ) c (1 + 1) = (4, -8)
  simp only [deCasteljau]
  show (1 - 2) • deCasteljau (2 : ℝ) c (0 + 1)
    + 2 • deCasteljau (2 : ℝ) (fun j => c (j + 1)) (0 + 1) = (4, -8)
  simp only [deCasteljau]
  show (1 - 2) • ((1 - 2) • ((0 : ℝ), (0 : ℝ)) + 2 • ((1 : ℝ), (2 : ℝ)))
    + 2 • ((1 - 2) • ((1 : ℝ), (2 : ℝ)) + 2 • ((2 : ℝ), (0 : ℝ)))
    = ((4 : ℝ), (-8 : ℝ))
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> norm_num

example : curve 2 c (2 : ℝ) = (4, -8) := by
  show (∑ j ∈ Finset.range (1 + 1 + 1),
    (bernsteinPolynomial ℝ 2 j).eval (2 : ℝ) • c j) = (4, -8)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  show ((bernsteinPolynomial ℝ 2 0).eval (2 : ℝ) • c 0
    + (bernsteinPolynomial ℝ 2 1).eval (2 : ℝ) • c 1)
    + (bernsteinPolynomial ℝ 2 2).eval (2 : ℝ) • c 2 = (4, -8)
  simp only [c, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_natCast, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  norm_num [smul_add, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]

example (c : ℕ → ℝ × ℝ) : curve 0 c (5 : ℝ) = c 0 :=
  (deCasteljau_eq_curve (5 : ℝ) c 0).symm

example : deCasteljau (1 / 3 : ℝ) s 2 = bernsteinPolynomial.deCasteljau (1 / 3 : ℝ) s 2 :=
  deCasteljau_real _ _ _

example : deCasteljau (1 / 2 : ℝ) s 1 = 1 / 2 := by
  show deCasteljau (1 / 2) s (0 + 1) = 1 / 2
  simp only [deCasteljau]
  show (1 - 1 / 2) • s 0 + (1 / 2) • s 1 = 1 / 2
  simp only [s, smul_eq_mul]
  norm_num

example : curve 2 s (2 : ℝ) = -4 := by
  show (∑ j ∈ Finset.range (1 + 1 + 1),
    (bernsteinPolynomial ℝ 2 j).eval (2 : ℝ) • s j) = -4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  show ((bernsteinPolynomial ℝ 2 0).eval (2 : ℝ) • s 0
    + (bernsteinPolynomial ℝ 2 1).eval (2 : ℝ) • s 1)
    + (bernsteinPolynomial ℝ 2 2).eval (2 : ℝ) • s 2 = -4
  simp only [s, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_natCast, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  norm_num [smul_eq_mul]

example : (-4 : ℝ) ∉ convexHull ℝ {s 0, s 1, s 2} := by
  intro hmem
  have hsub : ({s 0, s 1, s 2} : Set ℝ) ⊆ Set.Icc 0 1 := by
    intro x hx
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [Set.mem_Icc]
    rcases hx with rfl | rfl | rfl <;> norm_num
  have hIcc : convexHull ℝ (Set.Icc (0 : ℝ) 1) ⊆ Set.Icc 0 1 :=
    convexHull_min Set.Subset.rfl (convex_Icc 0 1)
  have hmem' := hIcc (convexHull_mono hsub hmem)
  simp only [Set.mem_Icc] at hmem'
  norm_num at hmem'

end MathlibExtTest.Interpolation.Bezier
