/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.PoissonLinearChain

/-! # Extended linear chain trick for Poisson event dwell times -/

@[expose] public section

namespace WantedExt.Biology.PoissonLinearChainWanted

open MeasureTheory
open scoped BigOperators
open Domains.Biology.Epidemiology.PoissonLinearChain

/-- **Extended linear chain trick.** For `k ≥ 1`, initial amounts `x₀, y₀ ≥ 0`, and
nonnegative, locally integrable rates and inflows, the Poisson `k`-th event mean-field
equations are equivalent to a `k`-stage chain whose sum is X and whose last-stage outflow
enters Y. Every chain has the explicit stage amounts
`z j t = x₀ * stageKernel r j t 0 + ∫ s in 0..t, IX s * stageKernel r j t s`, and
`0 ≤ z j t`. The Poisson weights obey the same chain relations starting from their diagonal
values. If Y's survival is `exp (-∫ μ)` for a nonnegative, locally integrable departure rate
`μ`, its equation is equivalent to `y' = IY + r * z k - μ * y` with `y 0 = y₀`.

Integrability is on every finite forward-time interval; differential equations hold almost
everywhere for locally absolutely continuous trajectories. No continuity of the rates or
eventual occurrence of the `k`-th event is assumed. The Y survival kernel is measurable in
entry time, takes values in `[0, 1]`, starts at one and is nonincreasing in observation time.

Source: P. J. Hurtado and A. S. Kirosingh, "Generalizations of the 'Linear Chain Trick':
Incorporating more flexible dwell time distributions into mean field ODE models", Journal of
Mathematical Biology 79 (2019), 1831–1883, https://doi.org/10.1007/s00285-019-01412-w;
preprint arXiv:1808.07571v1 (2018), https://doi.org/10.48550/arXiv.1808.07571, with the same
section, lemma and theorem numbering: Section 3.4, Lemma 2 and Theorem 3; Section 3.1.2,
Definition 1; Section 3.3, Corollary 1. -/
public theorem_wanted meanField_iff_stageChain
    (r IX IY : ℝ → ℝ) (SY : ℝ → ℝ → ℝ) (k : ℕ) (x₀ y₀ : ℝ)
    (x y : ℝ → ℝ) (hk : 1 ≤ k) (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀)
    (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t)
    (hIX : ∀ t : ℝ, 0 ≤ t → 0 ≤ IX t)
    (hIY : ∀ t : ℝ, 0 ≤ t → 0 ≤ IY t)
    (hrInt : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable r volume 0 T)
    (hIXInt : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IX volume 0 T)
    (hIYInt : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable IY volume 0 T)
    (hSYMeas : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (SY t) (volume.restrict (Set.Icc 0 t)))
    (hSYBounds : ∀ τ t : ℝ, 0 ≤ τ → τ ≤ t → 0 ≤ SY t τ ∧ SY t τ ≤ 1)
    (hSYDiag : ∀ τ : ℝ, 0 ≤ τ → SY τ τ = 1)
    (hSYMono : ∀ τ : ℝ, 0 ≤ τ → AntitoneOn (fun t => SY t τ) (Set.Ici τ)) :
    (∀ τ : ℝ, 0 ≤ τ →
      ODESolution (fun t => stageKernel r 1 t τ)
        (fun t => -r t * stageKernel r 1 t τ) τ 1 ∧
      ∀ j : ℕ, 2 ≤ j →
        ODESolution (fun t => stageKernel r j t τ)
          (fun t => r t * (stageKernel r (j - 1) t τ - stageKernel r j t τ)) τ 0) ∧
    (MeanField r IX IY SY k x₀ y₀ x y ↔
      ∃ z : ℕ → ℝ → ℝ, StageChain r IX k x₀ z ∧
        (∀ t : ℝ, 0 ≤ t → x t = ∑ j ∈ Finset.Icc 1 k, z j t) ∧
        Downstream r IY SY k y₀ z y) ∧
    (∀ z : ℕ → ℝ → ℝ, StageChain r IX k x₀ z →
      ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ t : ℝ, 0 ≤ t →
        IntervalIntegrable (fun s => IX s * stageKernel r j t s) volume 0 t ∧
        z j t = x₀ * stageKernel r j t 0 + ∫ s in 0..t, IX s * stageKernel r j t s ∧
        0 ≤ z j t) ∧
    (∀ μ : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → 0 ≤ μ t) →
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable μ volume 0 T) →
      (∀ τ t : ℝ, 0 ≤ τ → τ ≤ t → SY t τ = Real.exp (-intensity μ t τ)) →
      ∀ z : ℕ → ℝ → ℝ, StageChain r IX k x₀ z →
        (Downstream r IY SY k y₀ z y ↔
          ODESolution y (fun t => IY t + r t * z k t - μ t * y t) 0 y₀))

end WantedExt.Biology.PoissonLinearChainWanted
