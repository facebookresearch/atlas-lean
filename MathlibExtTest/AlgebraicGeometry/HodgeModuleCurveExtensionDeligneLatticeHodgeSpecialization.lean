/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtensionDeligneLatticeHodgeSpecialization

/-!
# Tests for specialization of the completed Hodge lattice
-/

noncomputable section

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures
open MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension
open WantedExt.AlgebraicGeometry.HodgeModuleCurveExtensionWanted

-- For the regular series 3 + X a constant term survives, but multiplying it by X kills that term.
example {V : ModuleCat.{0} ℚ} (C : RationalComplexification V)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 1)) :
    e (constantCoefficient C e
      (latticeEmbedding 1 (fun _ ↦ PowerSeries.C 3 + PowerSeries.X))) 0 = 3 ∧
    e (constantCoefficient C e
      (latticeEmbedding 1 (fun _ ↦ PowerSeries.X * (PowerSeries.C 3 + PowerSeries.X)))) 0 = 0 := by
  constructor <;> simp [constantCoefficient_latticeEmbedding_apply]

-- In rank zero the two subspaces agree independently of how the lattice is defined.
example {V : ModuleCat.{0} ℚ} (C : RationalComplexification V)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 0)) {w : ℤ}
    {H : PolarizedPeriodVariation C e w} {b : ℕ} (E : PeriodExtension C e H b) (p : ℤ) :
    ((hodgeLattice C e H b E p).restrictScalars ℂ).map (constantCoefficient C e) = E.F 0 (-p) := by
  have : Subsingleton C.complexSpace := e.injective.subsingleton
  exact Subsingleton.elim _ _

-- A client using degree one gets the decreasing filtration step at index minus one.
example (V : ModuleCat.{0} ℚ) [FiniteDimensional ℚ V] (C : RationalComplexification V) (r : ℕ)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) (w : ℤ)
    (H : PolarizedPeriodVariation C e w) (b : ℕ) (hb : 0 < b)
    (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (E : PeriodExtension C e H b) :
    ((hodgeLattice C e H b E 1).restrictScalars ℂ).map (constantCoefficient C e) = E.F 0 (-1) :=
  deligne_lattice_hodge_specialization V C r e w H b hb hT E 1
