/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.GompertzSurfaceDynamics
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Extinction, barriers, and terminal control in a surface-loss volume model

`IsForwardVolume` asks for a nonnegative path solving the field on a forward half-line, not
for extinction, monotonicity, or convergence. In the early phase, time is elapsed from the
jump; its initial value may be set to `resection η ε pre` without identifying the two stages.
The controlled phase is a different equation. Its measurable controls need not be continuous,
so its state equation is imposed almost everywhere on an absolutely continuous path.

Source: Sumit Roy, *A Mathematical Model to Predict Growth and Treatment for UPS Cancer*,
<https://doi.org/10.1007/s11538-026-01694-4>, author's version
<https://arxiv.org/html/2512.21620v3>, Theorem 2.1, Proposition 2, Theorems 4.1 and 4.4.
The equilibrium and jump properties are in `Domains.Biology.CancerGenomics.GompertzSurfaceLoss`.
-/

open Set MeasureTheory
open Domains.Biology.CancerGenomics.GompertzSurfaceLoss

namespace WantedExt.Biology.CancerGenomics.GompertzSurfaceDynamicsWanted

/-- Theorem 2.1(i), small-volume form: for every sufficiently small positive initial volume,
a nonnegative forward solution first hits zero no later than `6 (x a)^(1/3) / loss` time units
later and remains zero. A negative drift at an arbitrary volume is not the hypothesis. -/
public theorem_wanted smallVolume_firstZero {r K loss : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hloss : 0 < loss) : ∃ d > 0, ∀ (a : ℝ) (x : ℝ → ℝ),
    IsForwardVolume (growth r K loss) a x → x a ∈ Ioo 0 d →
    ∃ b ∈ Ioc a (a + 6 * (x a) ^ (1 / 3 : ℝ) / loss),
      (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ∈ Ici b, x t = 0

/-- Theorem 2.1(ii): the eventual gap below capacity depends on the coefficients, not on the
solution; the time from which the bound holds may depend on the solution. -/
public theorem_wanted eventually_below_capacity {r K loss : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hloss : 0 < loss) : ∃ d ∈ Ioo 0 K, ∀ (a : ℝ) (x : ℝ → ℝ),
    IsForwardVolume (growth r K loss) a x → x a ∈ Ioo 0 K →
    ∃ b ≥ a, ∀ t ≥ b, x t ≤ K - d

/-- Proposition 2, upper-barrier implication: the boundary inequality, including equality,
keeps an initially subthreshold nonnegative forward solution in the closed interval. It says
nothing about an initial state above `b`. -/
public theorem_wanted adjustedGrowth_forwardInvariant {r K loss δ b a : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hloss : 0 < loss) (hδ : 0 ≤ δ) (hb : 0 < b)
    (hbar : r * Real.log (K / b) - loss * b ^ (-1 / 3 : ℝ) ≤ δ) (x : ℝ → ℝ)
    (hx : IsForwardVolume (fun v ↦ growth r K loss v - δ * v) a x) (hstart : x a ∈ Icc 0 b) :
    MapsTo x (Ici a) (Icc 0 b)

/-- Theorem 4.1, equation (4.2), in forward physical time: the signed root profile gives the
uncut cube while positive. Its positive part cubed is the nonnegative continuation on the
whole half-line, including the first zero and subsequent times. -/
public theorem_wanted earlyGrowth_absorbedProfile {r κ a : ℝ} (hr : r ≠ 0) (hκ : 0 < κ)
    (x : ℝ → ℝ) (hx : IsForwardVolume (earlyGrowth r κ) a x) (hstart : 0 < x a) :
    ∀ t ≥ a, x t = (max 0 (rootProfile r κ (x a) (t - a))) ^ 3

/-- Theorem 4.1(i): negative net rate gives the first-zero time (4.3); strict decrease is
only up to extinction, not during the constant zero continuation. -/
public theorem_wanted earlyGrowth_negativeRate_extinction {r κ a : ℝ} (hr : r < 0) (hκ : 0 < κ)
    (x : ℝ → ℝ) (hx : IsForwardVolume (earlyGrowth r κ) a x) (hstart : 0 < x a) :
    let b := a + 3 / |r| * Real.log (1 + |r| * (x a) ^ (1 / 3 : ℝ) / κ)
    a < b ∧ StrictAntiOn x (Icc a b) ∧ (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ≥ b, x t = 0

/-- Theorem 4.1(ii): for positive net rate the threshold `(κ/r)^3` separates strict regression
up to a finite hit from strict growth. At equality the trajectory stays at the threshold. -/
public theorem_wanted earlyGrowth_positiveRate_threshold {r κ a : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (x : ℝ → ℝ) (hx : IsForwardVolume (earlyGrowth r κ) a x) (hstart : 0 < x a) :
    let vStar := (κ / r) ^ 3
    (x a < vStar → ∃ b > a, StrictAntiOn x (Icc a b) ∧
      (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ≥ b, x t = 0) ∧
    (x a = vStar → ∀ t ≥ a, x t = vStar) ∧
    (vStar < x a → StrictMonoOn x (Ici a))

/-- State identity used by Theorem 4.4: for an absolutely continuous solution of the controlled
multiplicative ODE, the terminal objective is obtained by integrating the actual equation. -/
public theorem_wanted controlledVolume_terminal {T cap budget : ℝ} (hT : 0 < T)
    {u ψ x : ℝ → ℝ} (hu : AdmissibleControl T cap budget u) (hψ : ContinuousOn ψ (Icc 0 T))
    (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hODE : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (-(ψ t * u t) * x t) t) :
    x T = terminalVolume T (x 0) ψ u

/-- Theorem 4.4: each minimizer for a positive initial volume has a nonnegative threshold.
Strict superlevel and sublevel conditions hold only almost everywhere on the time interval.
Ties retain the box and budget constraints, not a forced extreme value. A positive threshold
requires budget exhaustion; a slack budget allows a zero threshold. -/
public theorem_wanted minimizingControl_threshold {T cap budget v₀ α β τ : ℝ}
    (hT : 0 < T) (hcap : 0 < cap) (hbudget : 0 < budget) (hv : 0 < v₀)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hτ : 0 < τ)
    (hψ : ∀ t ∈ Icc 0 T, 0 ≤ sensitivity α β τ t)
    (u : ℝ → ℝ) (hu : AdmissibleControl T cap budget u)
    (hmin : ∀ w, AdmissibleControl T cap budget w →
      terminalVolume T v₀ (sensitivity α β τ) u ≤ terminalVolume T v₀ (sensitivity α β τ) w) :
    ∃ c ≥ 0, (0 < c → (∫ t in Icc 0 T, u t) = budget) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (c < sensitivity α β τ t → u t = cap) ∧ (sensitivity α β τ t < c → u t = 0)

end WantedExt.Biology.CancerGenomics.GompertzSurfaceDynamicsWanted
