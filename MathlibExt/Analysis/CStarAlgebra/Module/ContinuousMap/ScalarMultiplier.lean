/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.Module.Factorization
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Tactic.Ring

/-!
# Scalar multiplication on continuous-coefficient C-star modules

Let X be compact, B a possibly nonunital complex C-star algebra, and E a complete
right module over C(X, B). A continuous scalar function f acts on E so that
⟨z, f·x⟩(s) = f(s)·⟨z, x⟩(s). Right factorization proves existence, and the full
coefficient-valued inner product proves uniqueness. The action preserves the
right coefficient action and satisfies ‖f·x‖ ≤ ‖f‖‖x‖. Its adjoint is given by the
conjugated scalar function. All norms and scalar structures are those of E.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Topology RightActions

namespace CStarModule.ContinuousMap.ScalarMultiplier

universe uX uB uE
variable {X : Type uX} [TopologicalSpace X] [CompactSpace X]
variable {B : Type uB} [NonUnitalCStarAlgebra B]
variable [PartialOrder (C(X, B))ᵐᵒᵖ] [StarOrderedRing (C(X, B))ᵐᵒᵖ]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [SMul (C(X, B))ᵐᵒᵖ E] [CStarModule (C(X, B))ᵐᵒᵖ E] [CompleteSpace E]

/-- Pointwise scalar weighting of a continuous coefficient function. -/
def coefficientWeight (f : C(X, ℂ)) (b : (C(X, B))) : (C(X, B)) where
  toFun s := f s • b s
  continuous_toFun := f.continuous.smul b.continuous

@[simp]
theorem coefficientWeight_apply (f : C(X, ℂ)) (b : (C(X, B))) (s : X) :
    coefficientWeight (B := B) f b s = f s • b s := rfl

/-- A scalar function and a module vector have a value with the stated full inner products. -/
theorem exists_value (f : C(X, ℂ)) (x : E) :
    ∃ y : E, ∀ (z : E) (s : X),
      CStarModule.rightInner (B := (C(X, B))) z y s = f s • CStarModule.rightInner (B
        := (C(X, B))) z x s := by
  obtain ⟨v, b, hx⟩ := CStarModule.exists_right_factor_of_starOrderedRing (B := (C(X,
    B))) (E := E) x
  refine ⟨v <• coefficientWeight (B := B) f b, ?_⟩
  intro z s
  simp only [hx, CStarModule.rightInner_right_smul]
  change CStarModule.rightInner (B := (C(X, B))) z v s * (f s • b s) =
    f s • (CStarModule.rightInner (B := (C(X, B))) z v s * b s)
  exact mul_smul_comm _ _ _

/-- Scalar multiplication on a right module over the continuous coefficient algebra. -/
def apply (f : C(X, ℂ)) (x : E) : E := Classical.choose (exists_value (B := B) f x)

/-- The coefficient-valued inner product characterizes the scalar-function action. -/
theorem rightInner_apply (f : C(X, ℂ)) (x z : E) (s : X) :
    CStarModule.rightInner (B := (C(X, B))) z (apply (B := B) f x) s =
      f s • CStarModule.rightInner (B := (C(X, B))) z x s := Classical.choose_spec
        (exists_value (B := B) f x) z s

private theorem value_unique (f : C(X, ℂ)) (x y : E)
    (hy : ∀ (z : E) (s : X), CStarModule.rightInner (B := (C(X, B))) z y s =
      f s • CStarModule.rightInner (B := (C(X, B))) z x s) : y = apply (B := B) f x := by
  apply CStarModule.ext_rightInner (B := (C(X, B)))
  intro z
  apply _root_.ContinuousMap.ext
  intro s
  exact (hy z s).trans (rightInner_apply (B := B) f x z s).symm

/-- The action sends a factorization x = v·b to v·(f·b). -/
theorem apply_factor (f : C(X, ℂ)) (x v : E) (b : (C(X, B))) (hx : x = v <• b) :
    apply (B := B) f x = v <• coefficientWeight (B := B) f b := by
  symm
  apply value_unique (B := B)
  intro z s
  simp only [hx, CStarModule.rightInner_right_smul]
  exact mul_smul_comm _ _ _

/-- Scalar-function action is additive in the module vector. -/
theorem apply_add (f : C(X, ℂ)) (x y : E) : apply (B := B) f (x + y) = apply (B := B)
  f x + apply (B := B) f y := by
  symm
  apply value_unique (B := B)
  intro z s
  simp only [CStarModule.rightInner_add_right, rightInner_apply (B := B), smul_add,
    _root_.ContinuousMap.add_apply]

/-- Scalar-function action commutes with complex scalar multiplication. -/
theorem apply_smul (f : C(X, ℂ)) (c : ℂ) (x : E) : apply (B := B) f (c • x) = c •
  apply (B := B) f x := by
  symm
  apply value_unique (B := B)
  intro z s
  simp only [CStarModule.rightInner_smul_right, rightInner_apply (B := B),
    _root_.ContinuousMap.smul_apply,
    smul_smul]
  rw [mul_comm]

/-- Scalar-function action commutes with the right coefficient action. -/
theorem apply_right_smul (f : C(X, ℂ)) (x : E) (b : (C(X, B))) :
    apply (B := B) f (x <• b) = apply (B := B) f x <• b := by
  symm
  apply value_unique (B := B)
  intro z s
  simp only [CStarModule.rightInner_right_smul, rightInner_apply (B := B),
    _root_.ContinuousMap.mul_apply]
  exact smul_mul_assoc _ _ _

/-- Moving scalar-function action to the first inner-product argument conjugates the scalar. -/
theorem rightInner_apply_left (f : C(X, ℂ)) (x y : E) (s : X) :
    CStarModule.rightInner (B := (C(X, B))) (apply (B := B) f x) y s =
      star (f s) • CStarModule.rightInner (B := (C(X, B))) x y s := by
  calc
    CStarModule.rightInner (B := (C(X, B))) (apply (B := B) f x) y s =
        star (CStarModule.rightInner (B := (C(X, B))) y (apply (B := B) f x) s) := by
      exact (congrArg (fun g : (C(X, B)) => g s) (CStarModule.star_rightInner (B := (C(X, B))) y
        (apply (B := B) f x))).symm
    _ = star (f s • CStarModule.rightInner (B := (C(X, B))) y x s) := by rw
      [rightInner_apply (B := B)]
    _ = star (f s) • CStarModule.rightInner (B := (C(X, B))) x y s := by
      rw [star_smul]
      exact congrArg (fun b : B => star (f s) • b)
        (congrArg (fun g : (C(X, B)) => g s) (CStarModule.star_rightInner (B := (C(X, B))) y x))

/-- The self inner product scales pointwise by star(f(s))·f(s). -/
theorem selfGram_apply (f : C(X, ℂ)) (x : E) (s : X) :
    CStarModule.rightInner (B := (C(X, B))) (apply (B := B) f x) (apply (B := B) f x) s =
      (star (f s) * f s) • CStarModule.rightInner (B := (C(X, B))) x x s := by
  rw [rightInner_apply (B := B), rightInner_apply_left (B := B), smul_smul, mul_comm]

/-- The module norm of f·x is bounded by the supremum norm of f times the norm of x. -/
theorem norm_apply_le (f : C(X, ℂ)) (x : E) : ‖apply (B := B) f x‖ ≤ ‖f‖ * ‖x‖ := by
  have hp : ∀ s, ‖CStarModule.rightInner (B := (C(X, B))) (apply (B := B) f x) (apply
    (B := B) f x) s‖ ≤
      (‖f‖ * ‖x‖) ^ 2 := by
    intro s
    rw [selfGram_apply (B := B), norm_smul, norm_mul, norm_star]
    have hf : ‖f s‖ ≤ ‖f‖ := f.norm_coe_le_norm s
    have hx : ‖CStarModule.rightInner (B := (C(X, B))) x x s‖ ≤ ‖x‖ ^ 2 := by
      rw [← CStarModule.norm_rightInner_self (B := (C(X, B)))]
      exact (CStarModule.rightInner (B := (C(X, B))) x x).norm_coe_le_norm s
    calc
      (‖f s‖ * ‖f s‖) * ‖CStarModule.rightInner (B := (C(X, B))) x x s‖ ≤
          (‖f‖ * ‖f‖) * (‖x‖ * ‖x‖) :=
        mul_le_mul (mul_le_mul hf hf (norm_nonneg _) (norm_nonneg _))
          (by simpa only [pow_two] using hx) (norm_nonneg _) (mul_nonneg (norm_nonneg
            _) (norm_nonneg _))
      _ = (‖f‖ * ‖x‖) ^ 2 := by ring
  have hq : ‖CStarModule.rightInner (B := (C(X, B))) (apply (B := B) f x) (apply (B :=
    B) f x)‖ ≤ (‖f‖ * ‖x‖) ^ 2 :=
    (_root_.ContinuousMap.norm_le _ (sq_nonneg _)).2 hp
  rw [CStarModule.norm_rightInner_self] at hq
  have h := Real.sqrt_le_sqrt hq
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using h

/-- The bounded complex-linear operator induced by a scalar function. -/
def continuousLinearMap (f : C(X, ℂ)) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := apply (B := B) f
      map_add' := apply_add (B := B) f
      map_smul' := apply_smul (B := B) f }
    ‖f‖ (norm_apply_le (B := B) f)

/-- The scalar-function unit acts identically; the coefficient algebra B may be nonunital. -/
theorem apply_one (x : E) : apply (B := B) (1 : C(X, ℂ)) x = x := by
  symm
  apply value_unique (B := B)
  intro z s
  simp only [_root_.ContinuousMap.one_apply, one_smul]

/-- Adding scalar functions adds their actions on each vector. -/
theorem apply_function_add (f g : C(X, ℂ)) (x : E) : apply (B := B) (f + g) x = apply
  (B := B) f x + apply (B := B) g x := by
  symm
  apply value_unique (B := B)
  intro z s
  simp only [CStarModule.rightInner_add_right, rightInner_apply (B := B),
    _root_.ContinuousMap.add_apply, add_smul]

/-- Multiplying scalar functions composes their actions. -/
theorem apply_function_mul (f g : C(X, ℂ)) (x : E) : apply (B := B) (f * g) x = apply
  (B := B) f (apply (B := B) g x) := by
  symm
  apply value_unique (B := B)
  intro z s
  simp only [rightInner_apply (B := B), _root_.ContinuousMap.mul_apply, smul_smul]

/-- Scaling a scalar function scales its action on each vector. -/
theorem apply_function_smul (c : ℂ) (f : C(X, ℂ)) (x : E) : apply (B := B) (c • f) x =
  c • apply (B := B) f x := by
  symm
  apply value_unique (B := B)
  intro z s
  simp only [CStarModule.rightInner_smul_right, rightInner_apply (B := B),
    _root_.ContinuousMap.smul_apply, smul_smul, smul_eq_mul]

end CStarModule.ContinuousMap.ScalarMultiplier
