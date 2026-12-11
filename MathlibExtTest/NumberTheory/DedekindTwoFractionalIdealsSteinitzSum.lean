/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DedekindTwoFractionalIdealsSteinitzSum

open MetaMathlibExt
open scoped nonZeroDivisors

example (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (I : FractionalIdeal R⁰ K) (h : I ≠ 0) :
    Nonempty ((I × I) ≃ₗ[R] (R × ↥((I * I : FractionalIdeal R⁰ K) : Submodule R K))) :=
  dedekind_two_fractional_ideals_steinitz_sum R K I I h h
