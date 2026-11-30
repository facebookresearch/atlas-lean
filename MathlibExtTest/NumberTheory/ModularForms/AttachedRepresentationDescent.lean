/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AttachedRepresentationDescent

open MetaMathlibExt.DeligneSerre67

-- `det(1 - MT)` of the identity matrix.
example : (1 : Matrix (Fin 2) (Fin 2) ℚ).charpolyRev =
    1 - Polynomial.C 2 * Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 2 := by
  rw [charpolyRev_fin_two]
  norm_num [Matrix.trace_fin_two]
