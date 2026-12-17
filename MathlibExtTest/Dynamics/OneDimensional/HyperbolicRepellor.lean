/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.OneDimensional.HyperbolicRepellor
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for hyperbolic repellors

* On the real line, `0` is a hyperbolic repellor of `x ↦ 2 * x`, and `x ↦ x / 2` has none: its
  only fixed point is `0`, where its slope is `1 / 2`.
* On `[0, ∞)`, `0` is a hyperbolic repellor of `x ↦ 2 * |x|`, which has no derivative at `0` on
  the whole line: the derivative is taken within the interval.
-/

namespace MathlibExtTest.Dynamics.OneDimensional.HyperbolicRepellor

open MathlibExt.Dynamics.OneDimensional.HyperbolicRepellor

example : IsHyperbolicRepellor Set.univ (fun x => 2 * x) 0 := by
  refine ⟨Set.mem_univ _, by simp, ?_⟩
  rw [derivWithin_univ, deriv_const_mul_field', deriv_id'']
  norm_num

example (p : ℝ) : ¬ IsHyperbolicRepellor Set.univ (fun x => x / 2) p := by
  rintro ⟨-, -, h⟩
  rw [derivWithin_univ, deriv_div_const, deriv_id''] at h
  norm_num [abs_of_pos] at h

example : IsHyperbolicRepellor (Set.Ici 0) (fun x => 2 * |x|) 0 := by
  refine ⟨Set.self_mem_Ici, by simp, ?_⟩
  have heq : derivWithin (fun x : ℝ => 2 * |x|) (Set.Ici 0) 0 =
      derivWithin (fun x : ℝ => 2 * x) (Set.Ici 0) 0 :=
    derivWithin_congr (fun x hx => by simp [abs_of_nonneg (Set.mem_Ici.mp hx)]) (by simp)
  rw [heq, ((hasDerivAt_id 0).const_mul 2).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ici 0)]
  norm_num

end MathlibExtTest.Dynamics.OneDimensional.HyperbolicRepellor
