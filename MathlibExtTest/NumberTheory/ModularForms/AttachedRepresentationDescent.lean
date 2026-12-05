/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AttachedRepresentationDescent

open MetaMathlibExt.DeligneSerre67

-- The map `GL₂(ℚ) → GL₂(ℝ)` is injective.
example : Function.Injective
    (Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)) :=
  glMap_injective (algebraMap ℚ ℝ)
