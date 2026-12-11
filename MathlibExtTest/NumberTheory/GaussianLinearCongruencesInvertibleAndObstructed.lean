/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianLinearCongruencesInvertibleAndObstructed

open MetaMathlibExt

example : ¬IsUnit (Ideal.Quotient.mk (Ideal.span {(⟨11,3⟩ : GaussianInt)}) ⟨1,8⟩) :=
  gaussian_linear_congruences_invertible_and_obstructed.2.2.2.2.2
