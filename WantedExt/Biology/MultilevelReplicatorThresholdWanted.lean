/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Threshold for cooperation under multilevel replicator dynamics

Weak measure-valued solutions converge either to the all-defector Dirac mass or to a
steady-state density with positive cooperation, depending on whether the strength of
among-group selection exceeds the Hölder-exponent threshold.
-/

@[expose] public section

namespace WantedExt.Biology.MultilevelReplicatorThresholdWanted

open Filter MeasureTheory Set

noncomputable def holderExponentNearOne (μ₀ : Measure ℝ) : ℝ :=
  sInf {Θ : ℝ | 0 ≤ Θ ∧ ∃ L : ℝ, 0 < L ∧
    Tendsto (fun x : ℝ => (μ₀ (Set.Icc (1 - x) 1)).toReal / Real.rpow x Θ)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds L)}

noncomputable def multilevelThreshold (θ : ℝ) (πC πD G : ℝ → ℝ) : ℝ :=
  θ * (πD 1 - πC 1) / (G 1 - G 0)

def IsMultilevelSolution (πC πD G : ℝ → ℝ) (lam : ℝ) (μ₀ : Measure ℝ)
    (μ : ℝ → Measure ℝ) : Prop :=
  (∀ t, 0 ≤ t → IsProbabilityMeasure (μ t)) ∧
  (∀ t, 0 ≤ t → μ t (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
  μ 0 = μ₀ ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (fun u : ℝ => ∫ x, φ x ∂μ u)
      (∫ x, (x * (1 - x) * (πC x - πD x) * deriv φ x +
        lam * (G x - ∫ y, G y ∂μ t) * φ x) ∂μ t)
      (Set.Ici 0) t

def IsMultilevelSteadyState (πC πD G : ℝ → ℝ) (lam : ℝ) (ν : Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
    (∫ x, (x * (1 - x) * (πC x - πD x) * deriv φ x +
      lam * (G x - ∫ y, G y ∂ν) * φ x) ∂ν) = 0

def TendstoWeakly (μ : ℝ → Measure ℝ) (ν : Measure ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
    Tendsto (fun t : ℝ => ∫ x, g x ∂μ t) atTop (nhds (∫ x, g x ∂ν))

/-- **Threshold for cooperation under multilevel replicator dynamics.** Let `πC πD G : ℝ → ℝ`
be the cooperator and defector individual reproduction rates and the group-level
reproduction rate, continuously differentiable on `[0, 1]`, with an individual advantage
to defect (`πC x < πD x` for `x ∈ [0, 1]`) and a collective advantage to cooperate
(`G 0 < G 1`). Let `θ > 0` be the Hölder exponent of the initial density `f₀` near the
fully cooperative composition `x = 1`, and `λ > 0` the relative strength of among-group
to within-group selection. Densities are written as measures: the initial law is
`μ₀ = f₀ dx` with `μ₀ ≪ volume`, the solution is `μ t = f(t, ·) dx`, and it satisfies
the multilevel PDE `∂f/∂t = -∂/∂x[x(1-x)(πC - πD)f] + λf[G - ⟨G⟩]` in the weak sense
tested against `C¹` functions. With threshold `λ* = θ(πD 1 - πC 1)/(G 1 - G 0)`, as
`t → ∞`:
- if `λ ≤ λ*`, then `μ t` converges weakly to the Dirac mass at `x = 0` (all groups
  become pure defectors);
- if `λ* < λ`, then `μ t` converges weakly to a steady-state density `ν = f_θ^λ dx`
  with `ν ≪ volume` satisfying the stationary weak equation, with positive mean
  cooperation (`0 < ∫ x dν`), whose mean collective payoff is
  `⟨G⟩ = G 1 - (θ/λ)(πD 1 - πC 1) = (λ*/λ)G 0 + (1 - λ*/λ)G 1`, and the mean payoff
  along the solution converges to the same value.
The long-run mean payoff never exceeds `G 1`, and the payoff formula tends to `G 1` as
`λ → ∞` (shadow of lower-level selection).

Source: D. B. Cooney, S. A. Levin, Y. Mori, J. B. Plotkin, "Evolutionary dynamics
within and among competing groups", Proceedings of the National Academy of Sciences USA
120 (2023) e2216186120, equations [2]–[12] and [14] (PDE [5], characteristic
representation [6]–[7], Hölder exponent [8], threshold [9], steady-state payoff
[10]–[12]), with Proposition 2.1 of the SI Appendix,
https://doi.org/10.1073/pnas.2216186120. -/
theorem_wanted multilevelReplicator_threshold {θ lam : ℝ} (πC πD G : ℝ → ℝ)
    (μ₀ : Measure ℝ) (μ : ℝ → Measure ℝ)
    (hθ : 0 < θ) (hlam : 0 < lam)
    (hπC : ContDiffOn ℝ 1 πC (Set.Icc 0 1))
    (hπD : ContDiffOn ℝ 1 πD (Set.Icc 0 1))
    (hG : ContDiffOn ℝ 1 G (Set.Icc 0 1))
    (hdefect : ∀ x ∈ Set.Icc (0 : ℝ) 1, πC x < πD x)
    (hgroup : G 0 < G 1)
    (hHolder : holderExponentNearOne μ₀ = θ)
    (hμ₀ac : μ₀ ≪ MeasureTheory.volume)
    (hsol : IsMultilevelSolution πC πD G lam μ₀ μ) :
    (lam ≤ multilevelThreshold θ πC πD G →
      TendstoWeakly μ (Measure.dirac (0 : ℝ))) ∧
    (multilevelThreshold θ πC πD G < lam →
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        ν ≪ MeasureTheory.volume ∧
        IsMultilevelSteadyState πC πD G lam ν ∧
        TendstoWeakly μ ν ∧
        Tendsto (fun t : ℝ => ∫ x, G x ∂μ t) atTop
          (nhds (G 1 - θ / lam * (πD 1 - πC 1))) ∧
        (∫ x, G x ∂ν) = G 1 - θ / lam * (πD 1 - πC 1) ∧
        (∫ x, G x ∂ν) =
          multilevelThreshold θ πC πD G / lam * G 0 +
            (1 - multilevelThreshold θ πC πD G / lam) * G 1 ∧
        (∫ x, G x ∂ν) ≤ G 1 ∧
        0 < ∫ x, x ∂ν) ∧
    Tendsto (fun l : ℝ => G 1 - θ / l * (πD 1 - πC 1)) atTop (nhds (G 1))

end WantedExt.Biology.MultilevelReplicatorThresholdWanted
