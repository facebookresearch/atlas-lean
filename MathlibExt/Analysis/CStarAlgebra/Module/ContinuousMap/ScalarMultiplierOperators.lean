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

public import MathlibExt.Analysis.CStarAlgebra.Module.ContinuousMap.ScalarMultiplier
public import MathlibExt.Analysis.CStarAlgebra.Module.Adjointable

/-!
# Adjointable scalar-function action on continuous-coefficient modules

For a complete right module E over C(X, B), with X compact and B possibly
nonunital, scalar functions define adjointable operators on E. The adjoint of the
operator for f is the operator for star(f). The action gives a star-algebra
homomorphism C(X, ℂ) → End_(C(X,B))(E). Its operators commute with the right coefficient
action and satisfy ‖f·x‖ ≤ ‖f‖‖x‖ in the given module norm.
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

/-- The scalar-function operator with the conjugated function as its adjoint. -/
def operator (f : C(X, ℂ)) : CStarModule.AdjointableOperator.End (C(X, B)) E where
  toContinuousLinearMap := continuousLinearMap f
  adjoint := continuousLinearMap (star f)
  isAdjointPair' := (CStarModule.AdjointableOperator.isAdjointPair_iff_adjoint_inner _ _).2 (by
    intro x y
    apply _root_.ContinuousMap.ext
    intro s
    exact (rightInner_apply_left f x y s).trans (rightInner_apply (star f) y x s).symm)

/-- The operator acts by the factorization-independent scalar-function action. -/
theorem operator_apply (f : C(X, ℂ)) (x : E) : operator f x = apply f x := rfl

/-- The operator commutes with the given right coefficient action. -/
theorem operator_right_smul (f : C(X, ℂ)) (x : E) (b : (C(X, B))) :
    operator f (x <• b) = operator f x <• b := apply_right_smul f x b

/-- The operator satisfies the scalar-function supremum-norm bound on each vector. -/
theorem operator_vector_norm_le (f : C(X, ℂ)) (x : E) : ‖operator f x‖ ≤ ‖f‖ * ‖x‖ :=
  norm_apply_le f x

/-- The adjoint operator corresponds to scalar-function conjugation. -/
theorem operator_star (f : C(X, ℂ)) : star (operator (E := E) f) = operator (E := E) (star f) := by
  ext x
  rfl

/-- The scalar-function representation on the given right module. -/
def starAlgHom : C(X, ℂ) →⋆ₐ[ℂ] CStarModule.AdjointableOperator.End (C(X, B)) E where
  toFun := operator
  map_zero' := by
    ext x
    change apply (0 : C(X, ℂ)) x = 0
    simpa only [zero_smul] using
      (apply_function_smul (E := E) (0 : ℂ) (1 : C(X, ℂ)) x)
  map_one' := by ext x; exact apply_one x
  map_mul' f g := by ext x; exact apply_function_mul f g x
  map_add' f g := by ext x; exact apply_function_add f g x
  map_star' f := (operator_star f).symm
  commutes' c := by
    ext x
    rw [operator_apply, CStarModule.AdjointableOperator.algebraMap_apply]
    rw [Algebra.algebraMap_eq_smul_one, apply_function_smul, apply_one]

end CStarModule.ContinuousMap.ScalarMultiplier
