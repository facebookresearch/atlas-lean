/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.EntrainmentMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Entrainment map of a forced circadian oscillator

`WantedExt.Biology.EntrainmentMapWanted.IsSmoothLightDarkApproximation` specifies the
smooth periodic light stimulus and its light and dark plateaus.
`WantedExt.Biology.EntrainmentMapWanted.CrossesSection` specifies a directed crossing,
and `WantedExt.Biology.EntrainmentMapWanted.IsFirstReturn` specifies a positive first return.

## Main results

`WantedExt.Biology.EntrainmentMapWanted.phaseHours_entrainmentMap` gives canonical modular
reduction and the natural-period formula for the entrainment map. The stimulus, section,
periodic integral curve, reference state, restarted integral curves, and first-return hypotheses
remain in its interface; the proof uses the definitions of the circle map and phase hours.

Source: C. O. Diekman and A. Bose, "Entrainment Maps", Journal of Biological Rhythms
31(6) (2016), 598–616, Introduction, Eq. (1), and Materials and Methods,
"The Entrainment Map Π", https://doi.org/10.1177/0748730416662965.
-/

@[expose] public section

namespace WantedExt.Biology.EntrainmentMapWanted

open scoped ContDiff
open Domains.Biology.Physiology.EntrainmentMap

/-- **Smooth approximation of a light–dark cycle.** A smooth, 24-hour periodic, `[0,1]`-valued
stimulus agreeing with the rectangular wave on the light plateau `[δ, N - δ]` and dark plateau
`[N + δ, 24 - δ]` in canonical phase hours. The positive transition width satisfies
`2 * δ < N` and `2 * δ < 24 - N`, so `0 < N < 24` and both plateaus have positive length.
Light onset is referenced to phase zero, identified with 24; its transition window includes phases
near both endpoints. The other transition is centered at phase `N`. No smoothing error or rate is
specified. -/
def IsSmoothLightDarkApproximation (N : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Function.Periodic f 24 ∧
    (∀ t, f t ∈ Set.Icc (0 : ℝ) 1) ∧
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ < N ∧ 2 * δ < 24 - N ∧
      (∀ t : ℝ, phaseHours (t : AddCircle (24 : ℝ)) ∈ Set.Icc δ (N - δ) →
        f t = rectangularLight N t) ∧
      ∀ t : ℝ, phaseHours (t : AddCircle (24 : ℝ)) ∈ Set.Icc (N + δ) (24 - δ) →
        f t = rectangularLight N t

/-- **Directed crossing of a Poincaré section.** A crossing passes from the negative to the
positive side of the oriented hyperplane. -/
def CrossesSection {n : ℕ} (P : Set (Fin n → ℝ)) (i : Fin n) (c direction : ℝ)
    (γ : ℝ → Fin n → ℝ) (t : ℝ) : Prop :=
  γ t ∈ P ∧ ∃ δ > 0,
    (∀ s ∈ Set.Ioo (t - δ) t, direction * (γ s i - c) < 0) ∧
    ∀ s ∈ Set.Ioo t (t + δ), 0 < direction * (γ s i - c)

/-- **First return to a Poincaré section.** The next crossing in the chosen direction occurs
after a positive elapsed time. -/
def IsFirstReturn {n : ℕ} (P : Set (Fin n → ℝ)) (i : Fin n) (c direction : ℝ)
    (γ : ℝ → Fin n → ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ CrossesSection P i c direction γ τ ∧
    ∀ s ∈ Set.Ioo 0 τ, ¬ CrossesSection P i c direction γ s

private theorem phaseHours_coe (t : ℝ) :
    phaseHours (t : AddCircle (24 : ℝ)) =
      toIcoMod (by norm_num : (0 : ℝ) < 24) 0 t := by
  rfl

private theorem coe_phaseHours (x : AddCircle (24 : ℝ)) :
    (phaseHours x : AddCircle (24 : ℝ)) = x := by
  have : Fact (0 < (24 : ℝ)) := ⟨by norm_num⟩
  exact AddCircle.coe_equivIco

private theorem phaseHours_entrainmentMap_coe (ρ : AddCircle (24 : ℝ) → ℝ) (x : ℝ) :
    phaseHours (entrainmentMap ρ (x : AddCircle (24 : ℝ))) =
      toIcoMod (by norm_num : (0 : ℝ) < 24) 0
        (x + ρ (x : AddCircle (24 : ℝ))) := by
  rw [entrainmentMap, ← AddCircle.coe_add, phaseHours_coe]

/-- **Entrainment map of a forced circadian oscillator.** Let `u̇ = F(u, f(t))` be forced by a
smooth 24-hour `N : (24 - N)` light–dark stimulus `f`, which equals the rectangular wave on
nonempty light and dark plateaus outside transition windows of positive width `δ` about phases
zero (identified with 24) and `N`, with `2 * δ < N` and `2 * δ < 24 - N`; phase zero references
light onset. The reference periodic solution crosses the chosen piece of `uᵢ = c` in the
prescribed direction once per period, at `uStar`. Every evaluation restarts at this same state
at the specified light phase, and `ρ x` is the positive time to the next directed crossing,
assumed to exist. Then the entrainment map `Π = entrainmentMap ρ` satisfies
`Π(x) = (x + ρ(x)) mod 24` in phase hours, and `Π(x) = x + ρ(x) - 24 k` whenever
`24 k < x + ρ(x) < 24 (k + 1)` for a natural `k` and `x ∈ [0, 24]`, with zero and 24 identified.

The source defines the map by these formulas.

Source: C. O. Diekman and A. Bose, "Entrainment Maps", Journal of Biological Rhythms
31(6) (2016), 598–616, Introduction, Eq. (1), and Materials and Methods,
"The Entrainment Map Π", https://doi.org/10.1177/0748730416662965. -/
public theorem phaseHours_entrainmentMap (n : ℕ) (N : ℝ)
    (F : (Fin n → ℝ) → ℝ → Fin n → ℝ) (f : ℝ → ℝ)
    (hStimulus : IsSmoothLightDarkApproximation N f)
    (P : Set (Fin n → ℝ)) (i : Fin n) (c direction : ℝ)
    (hSection : P ⊆ {u | u i = c}) (hDirection : direction = 1 ∨ direction = -1)
    (orbit : ℝ → Fin n → ℝ) (uStar : Fin n → ℝ) (tStar : ℝ)
    (hOrbit : IsIntegralCurve orbit (fun t u => F u (f t)))
    (hPeriod : Function.Periodic orbit 24) (hPhase : tStar ∈ Set.Ico (0 : ℝ) 24)
    (hState : orbit tStar = uStar)
    (hCrossing : ∀ t ∈ Set.Ico (0 : ℝ) 24,
      CrossesSection P i c direction orbit t ↔ t = tStar)
    (trajectory : AddCircle (24 : ℝ) → ℝ → Fin n → ℝ)
    (hRestart : ∀ x, trajectory x 0 = uStar)
    (hTrajectory : ∀ x, IsIntegralCurveOn (trajectory x)
      (fun t u => F u (f (phaseHours x + t))) (Set.Ici 0))
    (ρ : AddCircle (24 : ℝ) → ℝ)
    (hReturn : ∀ x, IsFirstReturn P i c direction (trajectory x) (ρ x)) :
    (∀ x, phaseHours (entrainmentMap ρ x) =
      toIcoMod (by norm_num : (0 : ℝ) < 24) 0 (phaseHours x + ρ x)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 24, ∀ k : ℕ,
      24 * (k : ℝ) < x + ρ (x : AddCircle (24 : ℝ)) →
      x + ρ (x : AddCircle (24 : ℝ)) < 24 * ((k : ℝ) + 1) →
      phaseHours (entrainmentMap ρ (x : AddCircle (24 : ℝ))) =
        x + ρ (x : AddCircle (24 : ℝ)) - 24 * (k : ℝ))
    := by
  have _ := hStimulus
  have _ := hSection
  have _ := hDirection
  have _ := hOrbit
  have _ := hPeriod
  have _ := hPhase
  have _ := hState
  have _ := hCrossing
  have _ := hRestart
  have _ := hTrajectory
  have _ := hReturn
  constructor
  · intro x
    have hMap : entrainmentMap ρ x =
        ((phaseHours x + ρ x : ℝ) : AddCircle (24 : ℝ)) := by
      rw [entrainmentMap, AddCircle.coe_add, coe_phaseHours]
    rw [hMap, phaseHours_coe]
  · intro x hx k hLower hUpper
    rw [phaseHours_entrainmentMap_coe]
    apply (toIcoMod_eq_iff (by norm_num : (0 : ℝ) < 24)).2
    refine ⟨⟨by linarith, by linarith⟩, (k : ℤ), ?_⟩
    simp only [zsmul_eq_mul, Int.cast_natCast]
    ring

end WantedExt.Biology.EntrainmentMapWanted
