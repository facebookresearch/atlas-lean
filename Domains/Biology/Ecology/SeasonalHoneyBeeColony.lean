/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Seasonal honey bee colony model

The variables are the rescaled adult bee and mite populations in models (3) and (4) of
Chen et al. Time, season length, and peak phase are measured in days. The equations are
nonautonomous and the solution predicate only reads times at or after the initial time.
-/

@[expose] public section

namespace Domains.Biology.Ecology.SeasonalHoneyBeeColony

noncomputable section

structure Parameters where
  meanRate : ℝ
  mortality : ℝ
  halfSaturation : ℝ
  intensity : ℝ
  seasonLength : ℝ
  peakPhase : ℝ

def recruitment (K u : ℝ) : ℝ := u ^ 2 / (K + u ^ 2)

def recruitmentSlope (K u : ℝ) : ℝ := 2 * K * u / (K + u ^ 2) ^ 2

def layingRate (p : Parameters) (t : ℝ) : ℝ :=
  p.meanRate * (1 + p.intensity * Real.cos (2 * Real.pi * (t - p.peakPhase) / p.seasonLength))

def beeRHS (p : Parameters) (t u : ℝ) : ℝ :=
  layingRate p t * recruitment p.halfSaturation u - p.mortality * u

def miteGain (ω u : ℝ) : ℝ := ω * u / (1 + u)

def coupledRHS (p : Parameters) (ω dm t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (beeRHS p t z.1 - miteGain ω z.1 * z.2, (miteGain ω z.1 - dm) * z.2)

def criticalRate (p : Parameters) : ℝ := 2 * p.mortality * Real.sqrt p.halfSaturation

def lowerRoot (p : Parameters) (r : ℝ) : ℝ :=
  (r - Real.sqrt (r ^ 2 - 4 * p.mortality ^ 2 * p.halfSaturation)) / (2 * p.mortality)

def upperRoot (p : Parameters) (r : ℝ) : ℝ :=
  (r + Real.sqrt (r ^ 2 - 4 * p.mortality ^ 2 * p.halfSaturation)) / (2 * p.mortality)

def peakRate (p : Parameters) : ℝ := p.meanRate * (1 + p.intensity)

def troughRate (p : Parameters) : ℝ := p.meanRate * (1 - p.intensity)

def IsBeeSolution (p : Parameters) (u : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, 0 ≤ u t ∧ HasDerivWithinAt u (beeRHS p t (u t)) (Set.Ici 0) t

def IsCoupledSolution (p : Parameters) (ω dm : ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ∀ t ≥ 0, 0 ≤ z t ∧ HasDerivWithinAt z (coupledRHS p ω dm t (z t)) (Set.Ici 0) t

-- Nearby admissible solutions start at the same phase of the forcing, at time zero.
def IsStableAtInitialPhase {X : Type*} [MetricSpace X] (IsSolution : (ℝ → X) → Prop)
    (reference : ℝ → X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ trajectory : ℝ → X,
    IsSolution trajectory → dist (trajectory 0) (reference 0) < δ →
      ∀ t ≥ 0, dist (trajectory t) (reference t) < ε

end

end Domains.Biology.Ecology.SeasonalHoneyBeeColony
