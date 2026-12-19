/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinusThirtyOneClassPolynomialSplittingField

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open MetaMathlibExt Polynomial

example : Irreducible (Cubic.toPoly (⟨1,39491307,-58682638134,1566028350940383⟩ : Cubic ℚ)) :=
  (minus_thirty_one_class_polynomial_splitting_field (K:=AlgebraicClosure ℚ)).1
