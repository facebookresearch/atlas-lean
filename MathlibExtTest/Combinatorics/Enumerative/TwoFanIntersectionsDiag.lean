/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.TwoFanIntersectionsDiag
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

private def intersectionPoints (n : ℕ) : Set (ℝ × ℝ) :=
  let rayP : ℕ → Set (ℝ × ℝ) := fun s => {X | ∃ r : ℝ, 0 ≤ r ∧
    X = (-1 + r * Real.cos (Real.pi - 2 * Real.pi * s / n),
      r * Real.sin (Real.pi - 2 * Real.pi * s / n))}
  let rayQ : ℕ → Set (ℝ × ℝ) := fun t => {X | ∃ r : ℝ, 0 ≤ r ∧
    X = (1 + r * Real.cos (2 * Real.pi * t / n), r * Real.sin (2 * Real.pi * t / n))}
  {(-1, 0), (1, 0)} ∪ {X | X.2 ≠ 0 ∧ ∃ s < n, ∃ t < n, X ∈ rayP s ∧ X ∈ rayQ t}

example : (intersectionPoints 1).ncard = 2 := by
  have h := two_fan_ray_intersection_count_diag 1 (by omega)
  change ((intersectionPoints 1).ncard : ℚ) = _ at h
  norm_num [show Odd (1 : ℕ) from ⟨0, rfl⟩] at h
  exact_mod_cast h

example : (intersectionPoints 2).ncard = 2 := by
  have h := two_fan_ray_intersection_count_diag 2 (by omega)
  change ((intersectionPoints 2).ncard : ℚ) = _ at h
  norm_num [show ¬ Odd (2 : ℕ) by decide] at h
  exact_mod_cast h

example : (intersectionPoints 5).ncard = 8 := by
  have h := two_fan_ray_intersection_count_diag 5 (by omega)
  change ((intersectionPoints 5).ncard : ℚ) = _ at h
  norm_num [show Odd (5 : ℕ) from ⟨2, rfl⟩] at h
  exact_mod_cast h

example : (intersectionPoints 6).ncard = 4 := by
  have h := two_fan_ray_intersection_count_diag 6 (by omega)
  change ((intersectionPoints 6).ncard : ℚ) = _ at h
  norm_num [show ¬ Odd (6 : ℕ) by decide] at h
  exact_mod_cast h

end MetaMathlibExt
