/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.AnchoredHolderCompactness
import Mathlib.Topology.UnitInterval

open Set Filter Topology Metric unitInterval
open scoped BoundedContinuousFunction NNReal

-- The common modulus need not bound the values when no anchor has been specified.
example : UniformEquicontinuous (fun n : ℕ => fun _ : ℝ => (n : ℝ)) := by
  apply uniformEquicontinuous_of_common_holder_bound (C := 0) (r := 1) zero_lt_one
  simp

-- A nonzero prescribed value and zero Hölder constant are allowed in the compact-set result.
example : IsCompact {f : I →ᵇ ℝ | f 0 = 7 ∧ ∀ x y, dist (f x) (f y) ≤ 0 * dist x y ^ (1 : ℝ)} :=
  isCompact_anchored_holder (0 : I) (7 : ℝ) 0 zero_lt_one

-- At exponent one, the limit retains the very same Lipschitz bound and endpoint value.
example (F : ℕ → I → ℂ) (h₀ : ∀ n, F n 0 = 0)
    (h : ∀ n x y, ‖F n x - F n y‖ ≤ dist x y) :
    ∃ (φ : ℕ → ℕ) (g : I → ℂ), StrictMono φ ∧ TendstoUniformly (fun n => F (φ n)) g atTop ∧
      g 0 = 0 ∧ ∀ x y, ‖g x - g y‖ ≤ dist x y := by
  simpa using exists_uniform_subsequence_anchored_holder (0 : I) (C := 1) (r := 1) zero_lt_one
    (by norm_num) F h₀ (by simpa using h)
