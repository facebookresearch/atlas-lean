/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.BaseChange
public import Mathlib.Algebra.Field.Rat

open scoped TensorProduct

-- The trivial representation of `ℤ` on `ℚ` keeps its character `1` after base change to `ℚ`.
example : LinearMap.trace ℚ (ℚ ⊗[ℚ] ℚ)
    ((Representation.trivial ℚ (Multiplicative ℤ) ℚ).baseChange (L := ℚ) 1) = 1 := by
  rw [((Representation.trivial ℚ (Multiplicative ℤ) ℚ).finrank_baseChange_and_trace).2 1]
  simp
