/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareZeroPlaneHasNoPrimitiveAdditiveCharacter

open MetaMathlibExt TrivSqZeroExt

example (ψ : AddChar (TrivSqZeroExt (ZMod 3) (ZMod 3 × ZMod 3)) Circle) : ¬ψ.IsPrimitive := by
  obtain ⟨w,W,E⟩ := square_zero_plane_has_no_primitive_additive_character 3 ψ
  intro prim
  apply prim _ E
  intro h; apply W; apply inr_injective (R:=ZMod 3); simpa using h
