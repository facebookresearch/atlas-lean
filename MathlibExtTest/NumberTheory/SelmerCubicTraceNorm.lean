/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelmerCubicTraceNorm

open Polynomial MathlibExt.NumberTheory

-- At u = 1 + γ + γ² the trace is five and the norm is one.
example : let γ := AdjoinRoot.root (X ^ 3 - X - 1 : ℚ[X])
    Algebra.trace ℚ _ (1 + γ + γ^2) = 5 ∧ Algebra.norm ℚ (1 + γ + γ^2) = 1 := by
  have H := selmer_cubic_trace_norm 1 1 1
  norm_num only [one_smul, one_pow, mul_one, one_mul] at H
  exact H

#print axioms selmer_cubic_trace_norm
