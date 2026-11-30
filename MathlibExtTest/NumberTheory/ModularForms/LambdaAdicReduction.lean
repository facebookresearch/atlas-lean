/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.LambdaAdicReduction

open MetaMathlibExt.DeligneSerre67

-- The trace and determinant of `1` are determined by its characteristic polynomial.
example : (1 : Matrix (Fin 2) (Fin 2) ℚ).trace = (1 : Matrix (Fin 2) (Fin 2) ℚ).trace ∧
    (1 : Matrix (Fin 2) (Fin 2) ℚ).det = (1 : Matrix (Fin 2) (Fin 2) ℚ).det :=
  trace_det_eq_of_charpoly_eq rfl
