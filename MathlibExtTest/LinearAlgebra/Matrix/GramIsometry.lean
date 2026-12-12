/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GramIsometry
import Mathlib.Data.Fin.VecNotation

open Matrix Submodule

namespace MathlibExtTest.LinearAlgebra.Matrix.GramIsometry

-- Swapping two equal-length real vectors preserves the whole Gram matrix, even for a dependent
-- pair. Applying the isometry to real linear combinations recovers the norm test posed as an
-- exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., §6A, Exercise 7, p. 192.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    (∀ a b : ℝ, ‖a • u + b • v‖ = ‖b • u + a • v‖) ↔ ‖u‖ = ‖v‖ := by
  constructor
  · intro h; simpa using h 1 0
  · intro hn
    let x : Fin 2 → E := ![u, v]
    let y : Fin 2 → E := ![v, u]
    have hG : gram ℝ x = gram ℝ y := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [x, y, real_inner_comm v u, hn]
    obtain ⟨e, he⟩ := (gram_eq_iff_exists_linearIsometryEquiv_span x y).mp hG
    let U (i) : span ℝ (Set.range x) := ⟨x i, subset_span (Set.mem_range_self i)⟩
    intro a b
    calc
      ‖a • u + b • v‖ = ‖a • U 0 + b • U 1‖ := rfl
      _ = ‖e (a • U 0 + b • U 1)‖ := (e.norm_map _).symm
      _ = ‖b • u + a • v‖ := by
        rw [map_add, map_smul, map_smul]
        change ‖a • (e (U 0) : E) + b • (e (U 1) : E)‖ = _
        rw [show (e (U 0) : E) = v from he 0, show (e (U 1) : E) = u from he 1, add_comm]

-- These dependent complex pairs have equal lengths, but the off-diagonal Gram entries are i
-- and -i. A complex-linear isometry cannot identify them in the specified order.
example :
    let u : Fin 2 → ℂ := ![1, Complex.I]
    let v : Fin 2 → ℂ := ![1, -Complex.I]
    ¬ ∃ e : span ℂ (Set.range u) ≃ₗᵢ[ℂ] span ℂ (Set.range v),
      ∀ i, (e ⟨u i, subset_span (Set.mem_range_self i)⟩ : ℂ) = v i := by
  intro u v he
  have h := (gram_eq_iff_exists_linearIsometryEquiv_span u v).mpr he
  have hij := congrFun (congrFun h (0 : Fin 2)) (1 : Fin 2)
  change inner ℂ (1 : ℂ) Complex.I = inner ℂ (1 : ℂ) (-Complex.I) at hij
  norm_num [RCLike.inner_apply] at hij
  have hi := congrArg Complex.im hij
  norm_num at hi

end MathlibExtTest.LinearAlgebra.Matrix.GramIsometry
