/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Optics.FresnelDiffraction

/-!
# Tests for Fresnel diffraction by a planar screen

The quarter-turn phase checks the sign and the factor of two independently of the norm.
A blocked screen, a finite disk and the whole plane test the distinction between an ordinary
aperture integral and a one-sided limit.
-/

@[expose] public section

open MeasureTheory PhyslibExt.Optics.Fresnel

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Positive" => Set.Ioi (0 : ℝ)

example (ε : ℝ) :
    integrand ⟨Real.pi, Real.pi_pos⟩ ⟨1, zero_lt_one⟩
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ε 0 = Complex.I := by
  simp [integrand, EuclideanSpace.norm_single, Complex.exp_pi_div_two_mul_I]

example (k z : Positive) (x : Plane) :
    planeWaveField ⟨∅, MeasurableSet.empty⟩ k z x = some 0 := by
  rw [planeWaveField_of_measure_lt_top _ _ _ _ (by simp)]
  simp [gaussianField]

example (k z : Positive) (x : Plane) (r : ℝ) :
    let disk := Metric.ball (0 : Plane) r
    planeWaveField ⟨disk, measurableSet_ball⟩ k z x =
      some (gaussianField ⟨disk, measurableSet_ball⟩ k z x 0) :=
  planeWaveField_of_measure_lt_top _ _ _ _ Metric.isBounded_ball.measure_lt_top

example (k z : Positive) (x : Plane) :
    ¬ IntegrableOn (integrand k z x 0) Set.univ := by
  rw [integrableOn_undamped_iff ⟨Set.univ, MeasurableSet.univ⟩]
  simp

example (k z : Positive) (x : Plane) :
    IntegrableOn (integrand k z x 1) Set.univ :=
  integrableOn_integrand ⟨Set.univ, MeasurableSet.univ⟩ k z x zero_lt_one
