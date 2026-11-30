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

-- A rank-one extension of type (0, 0) has different fibers at the two possible indices.
-- Compute the image directly from constant sections, without the specialization theorem.
example {V : ModuleCat.{0} ℚ} (C : RationalComplexification V)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 1))
    {H : PolarizedPeriodVariation C e 0} (E : PeriodExtension C e H 1)
    (hF : ∀ t : ℂ, ‖t‖ < 1 → ∀ q : ℤ, E.F t q = if q ≤ 0 then ⊤ else ⊥) :
    let image := ((hodgeLattice C e H 1 E 1).restrictScalars ℂ).map (constantCoefficient C e)
    image = E.F 0 (-(1 : ℤ)) ∧ image ≠ E.F 0 1 := by
  intro image
  have htop : image = ⊤ := by
    apply top_unique
    intro v _
    let q : Fin 1 → PowerSeries ℂ := fun i ↦ PowerSeries.C (e v i)
    have hq : latticeEmbedding 1 q ∈ hodgeLattice C e H 1 E 1 := by
      apply latticeEmbedding_const_mem_hodgeLattice C e E 1 v (ε := 1) zero_lt_one
      · intro t ht
        simpa [Metric.mem_ball, dist_zero_right] using ht
      · intro t ht
        have ht' : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
        rw [hF t ht' (-1)]
        simp
    refine Submodule.mem_map.mpr ⟨latticeEmbedding 1 q, hq, ?_⟩
    apply e.injective
    apply PiLp.ext
    intro i
    simp [constantCoefficient_latticeEmbedding_apply, q]
  have hminus : E.F 0 (-(1 : ℤ)) = ⊤ := by simp [hF 0 (by simp)]
  have hplus : E.F 0 1 = ⊥ := by simp [hF 0 (by simp)]
  have : Nontrivial C.complexSpace := e.symm.injective.nontrivial
  simp [htop, hminus, hplus]

-- A client using degree one gets the decreasing filtration step at index minus one.
example (V : ModuleCat.{0} ℚ) [FiniteDimensional ℚ V] (C : RationalComplexification V) (r : ℕ)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) (w : ℤ)
    (H : PolarizedPeriodVariation C e w) (b : ℕ) (hb : 0 < b)
    (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (E : PeriodExtension C e H b) :
    ((hodgeLattice C e H b E 1).restrictScalars ℂ).map (constantCoefficient C e) = E.F 0 (-1) :=
  deligne_lattice_hodge_specialization V C r e w H b hb hT E 1
