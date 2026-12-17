/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Poisson event dwell times and linear chains

The model behind the extended linear chain trick of Hurtado and Kirosingh: the accumulated
intensity of a Poisson process, its stage weights and survival, the density of its `k`-th event
time, forward-time solutions of the stage equations, the `k`-stage chain and the mean-field and
downstream equations.

Source: P. J. Hurtado and A. S. Kirosingh, "Generalizations of the 'Linear Chain Trick':
Incorporating more flexible dwell time distributions into mean field ODE models", Journal of
Mathematical Biology 79 (2019), 1831–1883, https://doi.org/10.1007/s00285-019-01412-w.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.PoissonLinearChain

open MeasureTheory
open scoped BigOperators

/-- The accumulated Poisson intensity `∫ s in τ..t, r s` between entry time `τ` and observation
time `t`. -/
noncomputable def intensity (r : ℝ → ℝ) (t τ : ℝ) : ℝ :=
  ∫ s in τ..t, r s

/-- The stage weight `I ^ (j - 1) / (j - 1)! * exp (-I)` with `I = intensity r t τ`, for stage
indices `j ≥ 1`. -/
noncomputable def stageKernel (r : ℝ → ℝ) (j : ℕ) (t τ : ℝ) : ℝ :=
  intensity r t τ ^ (j - 1) / (Nat.factorial (j - 1) : ℝ) *
    Real.exp (-intensity r t τ)

/-- The survival weight `∑ j ∈ [1, k], stageKernel r j t τ`, for `k ≥ 1` and `0 ≤ τ ≤ t`. -/
noncomputable def survival (r : ℝ → ℝ) (k : ℕ) (t τ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, stageKernel r j t τ

/-- The function `r t * stageKernel r k t τ`, for `k ≥ 1` and `0 ≤ τ ≤ t`; when `r ≥ 0` and `r` is
integrable on `[τ, t]`, it is the density at `t` of the `k`-th event of a Poisson process with
rate `r` started at `τ`. -/
noncomputable def eventDensity (r : ℝ → ℝ) (k : ℕ) (t τ : ℝ) : ℝ :=
  r t * stageKernel r k t τ

/-- A forward-time solution with initial value `b` at `a`: locally absolutely continuous,
with the prescribed derivative almost everywhere on `(a, ∞)`. -/
def ODESolution (f v : ℝ → ℝ) (a b : ℝ) : Prop :=
  f a = b ∧
    (∀ T : ℝ, a ≤ T → AbsolutelyContinuousOnInterval f a T) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ioi a), HasDerivAt f (v t) t)

/-- `z` is a `k`-stage chain from `x₀`: `z 1` solves `z₁' = IX - r * z₁` with `z₁ 0 = x₀`, and
for `2 ≤ j ≤ k`, `z j` solves `z_j' = r * (z_{j-1} - z_j)` with `z_j 0 = 0`, each in the sense of
`ODESolution`. -/
def StageChain (r IX : ℝ → ℝ) (k : ℕ) (x₀ : ℝ) (z : ℕ → ℝ → ℝ) : Prop :=
  ODESolution (z 1) (fun t => IX t - r t * z 1 t) 0 x₀ ∧
    ∀ j : ℕ, 2 ≤ j → j ≤ k →
      ODESolution (z j) (fun t => r t * (z (j - 1) t - z j t)) 0 0

/-- The mean-field equations for X and Y: for every `t ≥ 0`, with `S = survival r k` and
`h = eventDensity r k`, the integrands `IX s * h t s`, `IX s * S t s` and
`(IY τ + x₀ * h τ 0 + ∫ s in 0..τ, IX s * h τ s) * SY t τ` are interval integrable on `[0, t]`,
`x t = x₀ * S t 0 + ∫ s in 0..t, IX s * S t s`, and
`y t = y₀ * SY t 0 + ∫ τ in 0..t, (IY τ + x₀ * h τ 0 + ∫ s in 0..τ, IX s * h τ s) * SY t τ`. -/
def MeanField (r IX IY : ℝ → ℝ) (SY : ℝ → ℝ → ℝ) (k : ℕ)
    (x₀ y₀ : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    IntervalIntegrable (fun s => IX s * eventDensity r k t s) volume 0 t ∧
    IntervalIntegrable (fun s => IX s * survival r k t s) volume 0 t ∧
    IntervalIntegrable (fun τ =>
      (IY τ + x₀ * eventDensity r k τ 0 +
        ∫ s in 0..τ, IX s * eventDensity r k τ s) * SY t τ) volume 0 t ∧
    x t = x₀ * survival r k t 0 + ∫ s in 0..t, IX s * survival r k t s ∧
    y t = y₀ * SY t 0 + ∫ τ in 0..t,
      (IY τ + x₀ * eventDensity r k τ 0 +
        ∫ s in 0..τ, IX s * eventDensity r k τ s) * SY t τ

/-- The equation for Y fed by its external inflow and the outflow of stage `k`: for every
`t ≥ 0`, `(IY τ + r τ * z k τ) * SY t τ` is interval integrable on `[0, t]` and
`y t = y₀ * SY t 0 + ∫ τ in 0..t, (IY τ + r τ * z k τ) * SY t τ`. -/
def Downstream (r IY : ℝ → ℝ) (SY : ℝ → ℝ → ℝ) (k : ℕ)
    (y₀ : ℝ) (z : ℕ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    IntervalIntegrable (fun τ => (IY τ + r τ * z k τ) * SY t τ) volume 0 t ∧
    y t = y₀ * SY t 0 + ∫ τ in 0..t, (IY τ + r τ * z k τ) * SY t τ

end Domains.Biology.Epidemiology.PoissonLinearChain
