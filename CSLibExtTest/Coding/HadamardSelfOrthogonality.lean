/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.HadamardSelfOrthogonality

open Cslib.CodingTheory Matrix

-- The two generator rows at order two overlap in exactly one nonzero column.
example : (Hadamard.generator 2 0) ⬝ᵥ (Hadamard.generator 2 1) = 1 := by decide +kernel

-- Self-orthogonality begins at order three, not at order two.
example : (¬ Hadamard.code 2 ≤ (Hadamard.code 2).dual) ∧
    Hadamard.code 3 ≤ (Hadamard.code 3).dual := by
  rw [hadamard_le_dual_iff, hadamard_le_dual_iff]
  decide
