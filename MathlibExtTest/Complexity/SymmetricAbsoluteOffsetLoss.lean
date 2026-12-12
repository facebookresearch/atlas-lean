/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SymmetricAbsoluteOffsetLoss
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (w z : I → ℝ) (hw : ∀ i, 0 < w i) (e : Equiv.Perm I)
    (we : ∀ i, w (e i) = w i) (ze : ∀ i, z (e i) = -z i) (b : ℝ) (i : I)
    (gap : |z i| < |b|) : (∑ i, w i * |z i|) < ∑ i, w i * |b + z i| := by
  have t := symmetric_absolute_offset_loss w z hw e we ze b
  have le := sub_nonneg.mp t.2.2.1
  have ne : (∑ i, w i * |b + z i|) ≠ ∑ i, w i * |0 + z i| :=
    fun h => gap.not_ge (t.2.2.2.1.mp h i)
  simpa using lt_of_le_of_ne le ne.symm
