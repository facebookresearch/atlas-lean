/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FractionalIdealHomColonMultiplication

open MetaMathlibExt
open scoped nonZeroDivisors

example {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (J : FractionalIdeal R⁰ K) (h : J ≠ 0) : Nonempty ((J / J) ≃ₗ[R] (J →ₗ[R] J)) := by
  obtain ⟨e, _⟩ := fractional_ideal_hom_colon_multiplication R K J J h h
  exact ⟨e⟩
