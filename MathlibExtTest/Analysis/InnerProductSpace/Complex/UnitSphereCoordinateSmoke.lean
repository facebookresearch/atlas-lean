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

import MathlibExt.Analysis.InnerProductSpace.Complex.UnitVector
import Mathlib.Tactic.NormNum

open scoped BigOperators

-- Both coordinates are nonzero; the second is nonreal.
example :
    (WithLp.toLp 2 (fun i : Fin 2 =>
      if i = 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ) * Complex.I) :
      EuclideanSpace ℂ (Fin 2)) ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖(3 / 5 : ℂ)‖ ^ 2 + ‖(4 / 5 : ℂ) * Complex.I‖ ^ 2) = 1
  norm_num [norm_mul, norm_div]

-- No hidden Nonempty premise: zero-dimensional Euclidean space has no unit vector.
example (x : EuclideanSpace ℂ (Fin 0)) :
    x ∉ Metric.sphere (0 : EuclideanSpace ℂ (Fin 0)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp
