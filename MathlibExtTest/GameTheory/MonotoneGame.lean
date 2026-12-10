/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MonotoneGame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FunProp

/-!
# Tests for `MathlibExt.GameTheory.MonotoneGame`

The bilinear zero-sum game on `[-1, 1]²`: player `0` chooses `x`, player `1` chooses `y`, and
player `0` pays `x y` to player `1`. It is a continuous game, monotone by
`isMonotone_of_zeroSum`, and `1`-smooth, its gradient operator being `(x, y) ↦ (y, -x)`; the
origin solves the variational inequality, so it is a Nash equilibrium by
`isNashEquilibrium_iff_solvesVariationalInequality`.
-/

namespace MathlibExtTest.GameTheory.MonotoneGame

open MathlibExt.GameTheory.MonotoneGame Set

/-- Both players act in `[-1, 1]`. -/
abbrev X : ∀ _ : Fin 2, Set ℝ := fun _ => Icc (-1) 1

/-- Player `0` pays `x y` to player `1`. -/
def f : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun z => z 0 * z 1, fun z => -(z 0 * z 1)]

theorem f_zero : f 0 = fun z => z 0 * z 1 := rfl

theorem f_one : f 1 = fun z => -(z 0 * z 1) := rfl

-- Each player's cost, as a function of the player's own action, is linear.
theorem f_update_zero (z : Fin 2 → ℝ) (a : ℝ) : f 0 (Function.update z 0 a) = a * z 1 := by
  simp [f_zero]

theorem f_update_one (z : Fin 2 → ℝ) (b : ℝ) : f 1 (Function.update z 1 b) = b * -z 0 := by
  simp only [f_one, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
    Function.update_of_ne]
  ring

theorem f_zero_update_one (z : Fin 2 → ℝ) (b : ℝ) : f 0 (Function.update z 1 b) = b * z 0 := by
  simp only [f_zero, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
    Function.update_of_ne]
  ring

-- A linear function of one real variable is convex and concave on `[-1, 1]`.
theorem convexOn_mul_const (c : ℝ) : ConvexOn ℝ (Icc (-1 : ℝ) 1) fun a => a * c :=
  ⟨convex_Icc _ _, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩

theorem concaveOn_mul_const (c : ℝ) : ConcaveOn ℝ (Icc (-1 : ℝ) 1) fun a => a * c :=
  ⟨convex_Icc _ _, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩

theorem differentiableAt_mul_const (c a : ℝ) : DifferentiableAt ℝ (fun b : ℝ => b * c) a := by
  fun_prop

-- The gradient operator is `(x, y) ↦ (y, -x)`.
theorem gradientOperator_f (z : Fin 2 → ℝ) :
    gradientOperator (E := fun _ => ℝ) f z = WithLp.toLp 2 ![z 1, -z 0] := by
  ext i
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [gradientOperator, PiLp.toLp_apply, f_update_zero, gradient_eq_deriv',
      Matrix.cons_val_zero]
    exact ((hasDerivAt_id (z 0)).mul_const (z 1)).deriv.trans (one_mul _)
  · simp only [gradientOperator, PiLp.toLp_apply, f_update_one, gradient_eq_deriv',
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ((hasDerivAt_id (z 1)).mul_const (-z 0)).deriv.trans (one_mul _)

example : IsContinuousGame (E := fun _ => ℝ) X f where
  nonempty _ := nonempty_Icc.2 (by norm_num)
  isCompact _ := isCompact_Icc
  convex _ := convex_Icc _ _
  contDiff := Fin.forall_fin_two.2 ⟨by rw [f_zero]; fun_prop, by rw [f_one]; fun_prop⟩
  convexOn := Fin.forall_fin_two.2
    ⟨fun x _ => by simpa only [f_update_zero] using convexOn_mul_const (x 1),
     fun x _ => by simpa only [f_update_one] using convexOn_mul_const (-x 0)⟩

theorem isMonotone_f : IsMonotone (E := fun _ => ℝ) X f := by
  refine isMonotone_of_zeroSum (fun z => by simp [f_zero, f_one]) (fun z _ => ?_) (fun z _ => ?_)
    (fun z _ => Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simpa only [f_update_zero] using convexOn_mul_const (z 1)
  · simpa only [f_zero_update_one] using concaveOn_mul_const (z 0)
  · simpa only [f_update_zero] using differentiableAt_mul_const (z 1) (z 0)
  · simpa only [f_zero_update_one] using differentiableAt_mul_const (z 0) (z 1)

example : IsSmooth (E := fun _ => ℝ) X f 1 := by
  intro z _ w _
  rw [gradientOperator_f, gradientOperator_f, one_mul, ← WithLp.toLp_sub, ← WithLp.toLp_sub,
    PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply le_of_eq
  congr 1
  simp only [Pi.sub_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  ring

theorem solvesVariationalInequality_zero :
    SolvesVariationalInequality (E := fun _ => ℝ) X f 0 := by
  refine ⟨fun i _ => by simp [X], fun y _ => ?_⟩
  rw [gradientOperator_f, PiLp.inner_apply]
  simp

example : IsNashEquilibrium (E := fun _ => ℝ) X f 0 :=
  (isNashEquilibrium_iff_solvesVariationalInequality
    (Fin.forall_fin_two.2
      ⟨by simpa only [f_update_zero] using convexOn_mul_const ((0 : Fin 2 → ℝ) 1),
       by simpa only [f_update_one] using convexOn_mul_const (-(0 : Fin 2 → ℝ) 0)⟩)
    (Fin.forall_fin_two.2
      ⟨by simpa only [f_update_zero] using differentiableAt_mul_const _ _,
       by simpa only [f_update_one] using differentiableAt_mul_const _ _⟩)).2
    solvesVariationalInequality_zero

end MathlibExtTest.GameTheory.MonotoneGame
