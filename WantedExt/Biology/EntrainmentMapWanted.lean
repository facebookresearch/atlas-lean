/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Tactic.NormNum

/-! # Entrainment map of a forced circadian oscillator -/

@[expose] public section

namespace WantedExt.Biology.EntrainmentMapWanted

open scoped Topology ContDiff

/-- **Phase in hours after light onset.** Hours after light onset, represented in `[0, 24)`. -/
noncomputable def phaseHours (x : AddCircle (24 : ℝ)) : ℝ :=
  letI : Fact (0 < (24 : ℝ)) := ⟨by norm_num⟩
  (AddCircle.equivIco (24 : ℝ) 0 x).val

/-- **Rectangular light–dark cycle.** Ideal `N : (24 - N)` light–dark cycle; zero denotes
darkness and one denotes light. -/
noncomputable def rectangularLight (N t : ℝ) : ℝ :=
  if phaseHours (t : AddCircle (24 : ℝ)) < N then 1 else 0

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

/-- **Stable fixed point of a circle map.** Fixed-point stability is measured in a local real
lift, including at the phase seam. -/
def StableFixedPoint (piMap : AddCircle (24 : ℝ) → AddCircle (24 : ℝ))
    (x : AddCircle (24 : ℝ)) : Prop :=
  Function.IsFixedPt piMap x ∧ ∃ (a d : ℝ) (p : ℝ → ℝ),
    (a : AddCircle (24 : ℝ)) = x ∧
    (∀ᶠ y in 𝓝 a, (p y : AddCircle (24 : ℝ)) = piMap (y : AddCircle (24 : ℝ))) ∧
    HasDerivAt p d a ∧ |d| < 1

/-- The entrainment map of a circadian oscillator `u̇ = F(u, f(t))` forced by a smooth
24-hour `N : (24 - N)` light–dark stimulus. The reference periodic solution crosses the
chosen piece of `uᵢ = c` in the prescribed direction once per period, at `uStar`.
Every evaluation restarts at this same state at the specified light phase. Assuming a
next directed crossing exists, its positive first-return time `ρ` defines
`Π(x) = (x + ρ(x)) mod 24`, with the stated open-branch formula for every natural `k`.
The phase domain identifies zero and 24, including exact multiples in the modulo rule.

Iteration gives the source's approximation to phases at successive section crossings
of one trajectory; no error bound or equality with that trajectory is asserted.
A fixed point with a differentiable local lift and derivative of absolute value less
than one is called stable and is read as an estimate of a one-to-one locking phase.
The definition does not assert that every fixed point has return time 24.
The smooth-approximation hypothesis constrains the stimulus itself to equal the
rectangular wave on nonempty light and dark plateaus, outside transition windows of
positive width `δ` about phases zero (identified with 24) and `N`, with
`2 * δ < N` and `2 * δ < 24 - N`. Phase zero references light onset.

Source: C. O. Diekman and A. Bose, "Entrainment Maps", Journal of Biological Rhythms
31(6) (2016), 598–616, Introduction, Eq. (1), and Materials and Methods,
"The Entrainment Map Π", https://doi.org/10.1177/0748730416662965. -/
public def_wanted entrainmentMap (n : ℕ) (N : ℝ)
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
    {piMap : AddCircle (24 : ℝ) → AddCircle (24 : ℝ) //
      (∀ x, piMap x = x + (ρ x : AddCircle (24 : ℝ))) ∧
      (∀ x, phaseHours (piMap x) =
        toIcoMod (by norm_num : (0 : ℝ) < 24) 0 (phaseHours x + ρ x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 24, ∀ k : ℕ,
        24 * (k : ℝ) < x + ρ (x : AddCircle (24 : ℝ)) →
        x + ρ (x : AddCircle (24 : ℝ)) < 24 * ((k : ℝ) + 1) →
        phaseHours (piMap (x : AddCircle (24 : ℝ))) =
          x + ρ (x : AddCircle (24 : ℝ)) - 24 * (k : ℝ)) ∧
      (((0 : ℝ) : AddCircle (24 : ℝ)) = ((24 : ℝ) : AddCircle (24 : ℝ))) ∧
      (∀ (x : AddCircle (24 : ℝ)) (j : ℕ), (piMap^[j + 1]) x = piMap ((piMap^[j]) x)) ∧
      ∀ x, StableFixedPoint piMap x ↔
        piMap x = x ∧ ∃ (a d : ℝ) (p : ℝ → ℝ),
          (a : AddCircle (24 : ℝ)) = x ∧
          (∀ᶠ y in 𝓝 a, (p y : AddCircle (24 : ℝ)) = piMap (y : AddCircle (24 : ℝ))) ∧
          HasDerivAt p d a ∧ |d| < 1}

end WantedExt.Biology.EntrainmentMapWanted
