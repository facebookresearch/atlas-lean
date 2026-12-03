/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Central.SkolemNoether
public import Mathlib.Algebra.Field.Rat

open TensorProduct

-- A central simple algebra over `ℚ` stays simple after base change to `ℚ`.
example (A : Type) [Ring A] [Algebra ℚ A] [IsSimpleRing A] [Algebra.IsCentral ℚ A] :
    IsSimpleRing (A ⊗[ℚ] ℚ) :=
  MathlibExt.Algebra.Central.SkolemNoether.isSimpleRing_tensorProduct
