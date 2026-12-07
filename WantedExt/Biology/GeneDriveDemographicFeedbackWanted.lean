/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace WantedExt.Biology.GeneDriveDemographicFeedbackWanted

open Filter Topology

/-- Wild-type per-capita birth rate `r * (1 - n) + 1` at total population density `n`. -/
def birthRate (r n : ℝ) : ℝ := r * (1 - n) + 1

/-- Drive-density reaction `D * ((1 - s) * (1 + O / (D + O)) * birthRate r (D + O) - 1)`, with
fitness cost `s` and death rate one. -/
noncomputable def driveReaction (r s D O : ℝ) : ℝ :=
  D * ((1 - s) * (1 + O / (D + O)) * birthRate r (D + O) - 1)

/-- Wild-type-density reaction `O * (O / (D + O) * birthRate r (D + O) - 1)`, with death rate
one. -/
noncomputable def wildReaction (r D O : ℝ) : ℝ :=
  O * (O / (D + O) * birthRate r (D + O) - 1)

/-- Total density of drive and wild-type individuals. -/
def totalDensity (D O : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := D t x + O t x

/-- Drive frequency `D t x / (D t x + O t x)`, the share of drive individuals in the total
density; biologically meaningful wherever total density is positive. -/
noncomputable def driveFrequency (D O : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  D t x / totalDensity D O t x

/-- For every `t > 0` and every `x`: `D` and `O` are nonnegative and twice differentiable in
`x`, and `∂ₜD = ∂ₓₓD + driveReaction r s D O`, `∂ₜO = ∂ₓₓO + wildReaction r D O`. -/
def IsDensitySolution (r s : ℝ) (D O : ℝ → ℝ → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ x,
    0 ≤ D t x ∧ 0 ≤ O t x ∧
    DifferentiableAt ℝ (D t) x ∧ DifferentiableAt ℝ (deriv (D t)) x ∧
    DifferentiableAt ℝ (O t) x ∧ DifferentiableAt ℝ (deriv (O t)) x ∧
    HasDerivAt (fun u => D u x)
      (deriv (deriv (D t)) x + driveReaction r s (D t x) (O t x)) t ∧
    HasDerivAt (fun u => O u x)
      (deriv (deriv (O t)) x + wildReaction r (D t x) (O t x)) t

/-- For every `t > 0` and every `x` with `n t x > 0`: `0 ≤ p ≤ 1`, `p` and `n` are twice
differentiable in `x`,
`∂ₜp = ∂ₓₓp + 2 ∂ₓ(log n) ∂ₓp + birthRate r n * s * p * (1 - p) * (p - (2 * s - 1) / s)` and
`∂ₜn = ∂ₓₓn + n * ((1 - s + s * (1 - p) ^ 2) * birthRate r n - 1)`. -/
def IsFrequencySolution (r s : ℝ) (p n : ℝ → ℝ → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ x, 0 < n t x →
    0 ≤ p t x ∧ p t x ≤ 1 ∧
    DifferentiableAt ℝ (p t) x ∧ DifferentiableAt ℝ (deriv (p t)) x ∧
    DifferentiableAt ℝ (n t) x ∧ DifferentiableAt ℝ (deriv (n t)) x ∧
    HasDerivAt (fun u => p u x)
      (deriv (deriv (p t)) x +
        2 * deriv (fun y => Real.log (n t y)) x * deriv (p t) x +
        birthRate r (n t x) * s * p t x * (1 - p t x) *
          (p t x - (2 * s - 1) / s)) t ∧
    HasDerivAt (fun u => n u x)
      (deriv (deriv (n t)) x +
        n t x * ((1 - s + s * (1 - p t x) ^ 2) * birthRate r (n t x) - 1)) t

/-- Frequency selection per unit birth rate, obtained from the difference between the drive
birth factor `(1 - s) * (2 - p)` and the wild-type birth factor `1 - p`. -/
def selection (s p : ℝ) : ℝ := p * (1 - p) * ((1 - s) * (2 - p) - (1 - p))

/-- The gene-drive model with demographic feedback: the density equations transform to the
frequency-density equations; at spatially homogeneous drive fixation, every positive initial
population converges to `max 0 (1 - s / (r * (1 - s)))`, and it tends to zero when
`r < s / (1 - s)`. For `s > 1/2`, frequency selection is bistable with threshold `(2*s - 1)/s`:
its only equilibria on `[0,1]` are zero, the threshold, and one, with negative selection below
the threshold, positive selection above it, stable endpoints, and an unstable threshold.

The change of variables is asserted only where total density is positive, using classical
solutions on `t > 0`. The fixation limit refers to the spatially homogeneous equation with a
continuous, positive initial population, rather than claiming unconditional monotone decrease.
Bistability is stated for the full frequency reaction at each density with positive per-capita
birth rate, including selection per unit birth rate at total density one.

Source: L. Girardin and F. Débarre, "Demographic feedbacks can hamper the spatial spread of a
gene drive", J. Math. Biol. 83 (2021), Section 1.6, Systems (9) and (10),
https://doi.org/10.1007/s00285-021-01702-2. -/
public theorem_wanted geneDrive_demographicFeedback (r s : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hs₁ : s < 1) :
    (∀ D O : ℝ → ℝ → ℝ, IsDensitySolution r s D O →
      IsFrequencySolution r s (driveFrequency D O) (totalDensity D O)) ∧
    (∀ u : ℝ → ℝ, ContinuousOn u (Set.Ici 0) → 0 < u 0 →
      (∀ t, 0 < t → HasDerivAt u (driveReaction r s (u t) 0) t) →
      Tendsto u atTop (𝓝 (max 0 (1 - s / (r * (1 - s))))) ∧
      (r < s / (1 - s) → Tendsto u atTop (𝓝 0))) ∧
    (∀ p : ℝ, selection s p = s * p * (1 - p) * (p - (2 * s - 1) / s)) ∧
    ((1 / 2 : ℝ) < s →
      0 < (2 * s - 1) / s ∧ (2 * s - 1) / s < 1 ∧
      (∀ n : ℝ, 0 < birthRate r n →
        (∀ p ∈ Set.Icc (0 : ℝ) 1, birthRate r n * selection s p = 0 ↔
          p = 0 ∨ p = (2 * s - 1) / s ∨ p = 1) ∧
        (∀ p ∈ Set.Ioo (0 : ℝ) ((2 * s - 1) / s),
          birthRate r n * selection s p < 0) ∧
        (∀ p ∈ Set.Ioo ((2 * s - 1) / s) 1, 0 < birthRate r n * selection s p) ∧
        deriv (fun p => birthRate r n * selection s p) 0 < 0 ∧
        deriv (fun p => birthRate r n * selection s p) 1 < 0 ∧
        0 < deriv (fun p => birthRate r n * selection s p) ((2 * s - 1) / s)))

end WantedExt.Biology.GeneDriveDemographicFeedbackWanted
