/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.Lipschitz.BoundedProduct
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Tests for products and finite sums of Lipschitz functions

* `x ↦ x * x` is Lipschitz with constant `2` on `[-1, 1]`.
* `x ↦ ∑ i : Fin 3, x` is Lipschitz with constant `3` on `ℝ`.
-/

namespace MathlibExtTest.Topology.MetricSpace.Lipschitz.BoundedProduct

open scoped NNReal

/-- `x ↦ x * x` is Lipschitz with constant `2` on `[-1, 1]`. -/
example : LipschitzOnWith 2 (fun x : ℝ => x * x) (Set.Icc (-1) 1) := by
  have hl : LipschitzOnWith 1 (fun x : ℝ => x) (Set.Icc (-1) 1) := LipschitzWith.id.lipschitzOnWith
  have hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |x| ≤ ((1 : ℝ≥0) : ℝ) := fun x hx => by
    simpa [abs_le] using hx
  have h := hl.mul_of_abs_le hl hb hb
  have e : (1 : ℝ≥0) * 1 + 1 * 1 = 2 := by norm_num
  rwa [e] at h

/-- `x ↦ ∑ i : Fin 3, x` is Lipschitz with constant `3` on `ℝ`. -/
example : LipschitzOnWith 3 (fun x : ℝ => ∑ _i : Fin 3, x) Set.univ := by
  have h := LipschitzOnWith.finset_sum (s := (Set.univ : Set ℝ)) (Finset.univ : Finset (Fin 3))
    (f := fun _ x => x) (K := fun _ => 1) fun i _ => LipschitzWith.id.lipschitzOnWith
  convert h using 1
  simp

end MathlibExtTest.Topology.MetricSpace.Lipschitz.BoundedProduct
