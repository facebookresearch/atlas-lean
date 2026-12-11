/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.PhytoplanktonLightSpectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

open PhytoplanktonLightSpectrum MeasureTheory Set

-- Proportional spectra of different mass distinguish (22) from separately normalized spectra.
example : nicheIndex (fun _ => 1) (fun _ => 2) = 1 / 3 := by
  norm_num [nicheIndex, visible, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]

-- No absorption is a boundary convention, not maximal niche separation.
example : nicheIndex (fun _ => 0) (fun _ => 0) = 0 := by simp [nicheIndex]

-- Test both orientations: the mass coordinate which must agree is the focal one.
example (m : Column) (x b : ℝ)
    (h : ∀ᵐ l ∂visible, m.absorb false l = 0 ∨ m.absorb true l = 0) :
    m.photons false x (fun i => if i then b else 0) = m.photons false x 0 ∧
      m.photons true x (fun i => if i then 0 else b) = m.photons true x 0 :=
  ⟨m.photons_eq_of_disjoint false x h rfl, m.photons_eq_of_disjoint true x h rfl⟩

-- With no drift, a constant potential c gives the positive constant mode at -c (not +c).
example (c : ℝ) : RobinMode 1 1 0 (fun _ => c) (-c) (fun _ => 1) := by
  refine ⟨⟨0, by norm_num, one_ne_zero⟩, 0, continuousOn_const, rfl, rfl, ?_, ?_⟩
  · intro x _
    simpa using (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt (s := Icc 0 1)
  · intro x _
    simpa using hasDerivAt_const x (0 : ℝ)

-- The two empty profiles are a stationary pair, but not a positive monoculture.
example (m : Column) : m.Equilibrium 0 := by
  exact ⟨fun _ _ _ => le_rfl, fun _ => Or.inl (fun _ _ => rfl)⟩

-- The local net growth vanishes for the balanced Monod flux, even at zero mortality and flux.
example (m : Column) (p : Bool → ℝ) (x : ℝ)
    (hg : m.growth false = MathlibExt.Biology.Dynamics.MichaelisMenten.mmRate 3 2)
    (hd : m.death false x = 0) (hs : m.photons false x p = 0) : m.netGrowth false x p = 0 := by
  apply (m.monod_critical_flux false x p hg (by norm_num) (by simp [hd]) (by norm_num [hd])
    (by simp [hs])).2.mpr
  simp [hs, hd]
