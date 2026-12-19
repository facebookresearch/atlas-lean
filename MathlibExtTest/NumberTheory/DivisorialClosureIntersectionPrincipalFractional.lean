/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorialClosureIntersectionPrincipalFractional

open MetaMathlibExt FractionalIdeal
open scoped nonZeroDivisors

example (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {I : FractionalIdeal R⁰ K} (h : I ≠ 0) (le : I ≤ 1) {x : K} (hx : x ∈ I⁻¹⁻¹) :
    x ∈ (1 : FractionalIdeal R⁰ K) := by
  have H := (divisorial_closure_intersection_principal_fractional R K I h x).mp hx 1 one_ne_zero
  simpa using H (by simpa using le)
