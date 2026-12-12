/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.VectorMeasure.LebesgueDecompositionArbitrary

/-! # Checks for decomposition over arbitrary positive measures -/

open MeasureTheory VectorMeasure

-- No nonzero signed measure can be singular with respect to itself.
example (v : SignedMeasure Bool) (hs : v ⟂ᵥ v) : v = 0 :=
  VectorMeasure.eq_zero_of_absolutelyContinuous_of_mutuallySingular (fun {_} h ↦ h) hs

-- Against zero, existence must still produce two parts with the prescribed sum.
example (v : SignedMeasure Bool) : ∃ a s : SignedMeasure Bool, a + s = v ∧
    a ≪ᵥ (0 : Measure Bool).toENNRealVectorMeasure := by
  let : IsFiniteMeasure v.variation := v.isFiniteMeasure_variation
  obtain ⟨a, s, hadd, ha, _⟩ :=
    VectorMeasure.exists_lebesgueDecomposition_of_isFiniteMeasure_variation v (0 : Measure Bool)
  exact ⟨a, s, hadd, ha⟩

-- At a zero total and reference, uniqueness identifies both components, not only their sum.
example (a s : SignedMeasure Bool) (h : a + s = 0)
    (ha : a ≪ᵥ (0 : Measure Bool).toENNRealVectorMeasure)
    (hs : s ⟂ᵥ (0 : Measure Bool).toENNRealVectorMeasure) : a = 0 ∧ s = 0 :=
  VectorMeasure.lebesgueDecomposition_unique (ν₁' := 0) (ν₂' := 0) (by simpa using h) ha hs
    (VectorMeasure.AbsolutelyContinuous.zero _) VectorMeasure.MutuallySingular.zero_left

-- The product-valued vector theorem does not require a separate scalar representation.
example (v : VectorMeasure Bool (ℝ × ℝ)) [IsFiniteMeasure v.variation] :
    ∃! u : VectorMeasure Bool (ℝ × ℝ) × VectorMeasure Bool (ℝ × ℝ),
      u.1 + u.2 = v ∧ u.1 ≪ᵥ (Measure.dirac true).toENNRealVectorMeasure ∧
      u.2 ⟂ᵥ (Measure.dirac true).toENNRealVectorMeasure :=
  VectorMeasure.existsUnique_lebesgueDecomposition v (Measure.dirac true)

-- An imaginary point mass is allowed with an arbitrary, possibly non-sigma-finite reference.
example (m : Measure Bool) : ∃! u : ComplexMeasure Bool × ComplexMeasure Bool,
    u.1 + u.2 = VectorMeasure.dirac false Complex.I ∧ u.1 ≪ᵥ m.toENNRealVectorMeasure ∧
      u.2 ⟂ᵥ m.toENNRealVectorMeasure :=
  ComplexMeasure.existsUnique_lebesgueDecomposition (VectorMeasure.dirac false Complex.I) m

-- Real negative point mass with reference measure supported at the other point.
example : ∃! u : SignedMeasure Bool × SignedMeasure Bool,
    u.1 + u.2 = VectorMeasure.dirac false (-2 : ℝ) ∧
      u.1 ≪ᵥ (Measure.dirac true).toENNRealVectorMeasure ∧
      u.2 ⟂ᵥ (Measure.dirac true).toENNRealVectorMeasure :=
  SignedMeasure.existsUnique_lebesgueDecomposition (VectorMeasure.dirac false (-2 : ℝ))
    (Measure.dirac true)
