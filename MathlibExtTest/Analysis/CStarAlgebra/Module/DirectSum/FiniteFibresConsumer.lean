/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.CStarAlgebra.Module.DirectSum.Algebraic
import MathlibExt.Analysis.CStarAlgebra.Module.DirectSum.Completion
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Tactic.NormNum

/-!
Two actual right self-module fibres over the non-scalar algebra `ℂ × ℂ`.
The coefficient inner product is `(1, 4)` and the induced module norm is two;
this distinguishes the coefficient norm from a scalar Euclidean sum of squares.
-/

namespace MathlibExtTest.FiniteFibresConsumer

noncomputable section

open scoped CStarAlgebra CStarModule.Right RightActions
open CStarModule CStarModule.DirectSum

set_option autoImplicit false

private abbrev Coeff := ℂ × ℂ

local instance : PartialOrder Coeffᵐᵒᵖ := CStarAlgebra.spectralOrder Coeffᵐᵒᵖ
local instance : StarOrderedRing Coeffᵐᵒᵖ := CStarAlgebra.spectralOrderedRing Coeffᵐᵒᵖ
private abbrev Fibres : Fin 2 → Type := fun _ => Coeff
private abbrev FiniteSum := Algebraic Coeff Fibres

private def p : Coeff := (1, 0)
private def q : Coeff := (0, 2)
private def vector : FiniteSum :=
  single (B := Coeff) (E := Fibres) 0 p + single (B := Coeff) (E := Fibres) 1 q

private theorem self_inner (x y : Coeff) :
    inner Coeffᵐᵒᵖ x y = MulOpposite.op (star x * y) := by
  apply MulOpposite.unop_injective
  exact CStarModule.Right.rightInner_self x y

private theorem vector_inner :
    algebraicInner vector vector = MulOpposite.op ((1, 4) : Coeff) := by
  rw [← inner_eq_algebraicInner]
  simp only [vector, CStarModule.inner_add_left, CStarModule.inner_add_right]
  rw [inner_single_same,
    inner_single_ne (by decide : (0 : Fin 2) ≠ 1),
    inner_single_ne (by decide : (1 : Fin 2) ≠ 0), inner_single_same]
  rw [self_inner, self_inner]
  simp only [add_zero, zero_add]
  apply MulOpposite.unop_injective
  change star p * p + star q * q = ((1, 4) : Coeff)
  ext <;> norm_num [p, q]

private theorem vector_norm : ‖vector‖ = 2 := by
  rw [norm_algebraic, vector_inner, MulOpposite.norm_op]
  change Real.sqrt (max ‖(1 : ℂ)‖ ‖(4 : ℂ)‖) = 2
  norm_num
  have hsqrt := Real.sqrt_sq_eq_abs (2 : ℝ)
  have hsquare : (2 : ℝ) ^ 2 = 4 := by norm_num
  have habs : |(2 : ℝ)| = 2 := by norm_num
  rw [hsquare, habs] at hsqrt
  exact hsqrt

example : CStarModule Coeffᵐᵒᵖ FiniteSum := inferInstance

example : CStarModule Coeffᵐᵒᵖ (Completed Coeff Fibres) := inferInstance

-- Both coordinates retain their actual, distinct coefficient values.
example : toDFinsupp vector 0 = p ∧ toDFinsupp vector 1 = q := by
  constructor
  · change toDFinsupp
      (single (B := Coeff) (E := Fibres) 0 p + single (B := Coeff) (E := Fibres) 1 q) 0 = p
    rw [map_add, DFinsupp.add_apply, single_apply_same,
      single_apply_ne (i := 1) (j := 0) (by decide)]
    exact add_zero p
  · change toDFinsupp
      (single (B := Coeff) (E := Fibres) 0 p + single (B := Coeff) (E := Fibres) 1 q) 1 = q
    rw [map_add, DFinsupp.add_apply,
      single_apply_ne (i := 0) (j := 1) (by decide), single_apply_same]
    exact zero_add q

example : algebraicInner vector vector = MulOpposite.op ((1, 4) : Coeff) :=
  vector_inner

example : ‖vector‖ = 2 := vector_norm

-- Completion is the original isometric algebraic inclusion on the same vector.
example :
    algebraicInclusion (B := Coeff) (E := Fibres) vector =
      (vector : Completed Coeff Fibres) :=
  algebraicInclusion_apply vector

example : ‖algebraicInclusion (B := Coeff) (E := Fibres) vector‖ = 2 := by
  calc
    ‖algebraicInclusion (B := Coeff) (E := Fibres) vector‖ = ‖vector‖ :=
      (algebraicInclusion (B := Coeff) (E := Fibres)).norm_map vector
    _ = 2 := vector_norm

-- The same nonzero coefficient vector has nonzero inner product in one fibre.
example :
    inner Coeffᵐᵒᵖ (completedSingle (B := Coeff) (E := Fibres) 0 p)
      (completedSingle (B := Coeff) (E := Fibres) 0 p) =
      MulOpposite.op ((1, 0) : Coeff) := by
  rw [inner_completedSingle_same, self_inner]
  congr 1
  ext <;> norm_num [p]

-- Identical nonzero coefficient vectors in different fibres are orthogonal.
example :
    inner Coeffᵐᵒᵖ (completedSingle (B := Coeff) (E := Fibres) 0 p)
      (completedSingle (B := Coeff) (E := Fibres) 1 p) = 0 :=
  inner_completedSingle_ne (B := Coeff) (E := Fibres) (i := 0) (j := 1)
    (by decide : (0 : Fin 2) ≠ 1) p p

end

end MathlibExtTest.FiniteFibresConsumer
