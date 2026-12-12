/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.PeriodicPackingDensity

/-!
# Upper density of periodic packings: API checks

Consumers with the exact binders of the public statements and an axiom audit of every public
declaration.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.PeriodicPackingDensity

open MathlibExt.Geometry.PeriodicPackingDensity MathlibExt.Analysis.Fourier.CohnElkiesLP
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MeasureTheory Metric
open scoped FourierTransform SchwartzMap

noncomputable section

/-- The integer lattice `ℤ⁴` has covolume one. -/
example : volume (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) = 1 :=
  volume_fundamentalDomain_basisFun

/-- The covolume of a basis lattice is `latticeDet (basisEquiv b)`. -/
example (b : Module.Basis (Fin 4) ℝ Space) :
    volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (latticeDet (basisEquiv b)) :=
  volume_fundamentalDomain b

/-- At the standard basis the covolume is one, so `latticeDet (basisEquiv e) = 1`. -/
example : latticeDet (basisEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) = 1 := by
  have h := volume_fundamentalDomain (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [volume_fundamentalDomain_basisFun] at h
  have h1 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (latticeDet_pos _).le] at h1
  exact h1.symm

/-- The counting rung named in `CohnElkiesLP` is now a theorem. -/
example : PeriodicUpperDensityLe := periodicUpperDensityLe

/-- The Cohn–Elkies density bound for periodic packings, with no extra hypothesis. -/
example {P : Packing} (hP : P.IsPeriodic) (hne : P.centers.Nonempty) (f : 𝓢(Space, ℂ))
    (hf : ∀ y, 2 * P.radius ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re)
    (hF0 : 0 < (𝓕 (⇑f) 0).re) :
    upperDensity P ≤ ENNReal.ofReal
      ((volume (ball (0 : Space) P.radius)).toReal * (f 0).re / (𝓕 (⇑f) 0).re) :=
  upperDensity_le_of_isPeriodic_cohnElkies hP hne f hf hFf hF0

#print axioms volume_fundamentalDomain_basisFun
#print axioms volume_fundamentalDomain
#print axioms card_mul_volume_fundamentalDomain_le
#print axioms volume_coset_balls_inter_ball_mul_le
#print axioms volume_packingRegion_inter_ball_mul_le
#print axioms finiteRadiusDensity_le
#print axioms periodicUpperDensityLe
#print axioms upperDensity_le_of_isPeriodic_cohnElkies

end

end MathlibExtTest.Geometry.PeriodicPackingDensity
