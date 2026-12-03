/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.GompertzSurfaceDynamics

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
open Domains.Biology.CancerGenomics.GompertzSurfaceDynamics

namespace WantedExt.Biology.CancerGenomics.GompertzSurfaceDynamicsWanted

/-- Theorem 2.1(i), for `r,K,loss > 0`: there is `d > 0` such that any nonnegative forward
solution with `0 < x(a) < d` first hits zero within `6 x(a)^(1/3)/loss` time units and
remains zero thereafter. Negative drift at an arbitrary volume is not the hypothesis. -/
public theorem_wanted smallVolume_firstZero {r K loss : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hloss : 0 < loss) : ∃ d > 0, ∀ (a : ℝ) (x : ℝ → ℝ),
    IsForwardVolume (growth r K loss) a x → x a ∈ Ioo 0 d →
    ∃ b ∈ Ioc a (a + 6 * (x a) ^ (1 / 3 : ℝ) / loss),
      (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ∈ Ici b, x t = 0

/-- Theorem 2.1(ii): if `r,K,loss > 0`, then there is a gap `0 < d < K` such that each
nonnegative forward solution with `0 < x(a) < K` satisfies `x(t) ≤ K − d` for every
`t ≥ b`, for some `b ≥ a` depending on the solution. The gap itself is uniform. -/
public theorem_wanted eventually_below_capacity {r K loss : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hloss : 0 < loss) : ∃ d ∈ Ioo 0 K, ∀ (a : ℝ) (x : ℝ → ℝ),
    IsForwardVolume (growth r K loss) a x → x a ∈ Ioo 0 K →
    ∃ b ≥ a, ∀ t ≥ b, x t ≤ K - d

/-- Proposition 2, upper barrier: let `r,K,loss,b > 0` and `δ ≥ 0` with
`δ ≥ r log(K/b) − loss b^(−1/3)`. A nonnegative forward solution of
`x′ = growth(r,K,loss,x) − δ x` starting in `[0,b]` stays in `[0,b]` at every later time.
The hypothesis includes equality and says nothing about trajectories starting above `b`. -/
public theorem_wanted adjustedGrowth_forwardInvariant {r K loss δ b a : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hloss : 0 < loss) (hδ : 0 ≤ δ) (hb : 0 < b)
    (hbar : r * Real.log (K / b) - loss * b ^ (-1 / 3 : ℝ) ≤ δ) (x : ℝ → ℝ)
    (hx : IsForwardVolume (fun v ↦ growth r K loss v - δ * v) a x) (hstart : x a ∈ Icc 0 b) :
    MapsTo x (Ici a) (Icc 0 b)

/-- Theorem 4.1, equation (4.2): for a positive initial volume and `r ≠ 0`, the positive
part of the signed root profile, cubed, solves the IVP on the whole forward half-line,
including at first contact with zero. It is the unique nonnegative solution there (not
before the initial time). The profile allows zero surface loss as in Table 1; the
finite-extinction assertion below requires strictly positive loss. -/
public theorem_wanted earlyGrowth_absorbedProfile {r κ v₀ : ℝ} (hr : r ≠ 0) (hκ : 0 ≤ κ)
    (hv₀ : 0 < v₀) (a : ℝ) :
    let φ := fun t : ℝ ↦ (max 0 (rootProfile r κ v₀ (t - a))) ^ 3
    φ a = v₀ ∧ IsForwardVolume (earlyGrowth r κ) a φ ∧
      ∀ x, x a = v₀ → IsForwardVolume (earlyGrowth r κ) a x → EqOn x φ (Ici a)

/-- Theorem 4.1(i): for `r < 0`, `κ > 0` and `x(a) > 0`, a nonnegative forward solution
first reaches zero at `b = a + (3/|r|) log(1 + |r| x(a)^(1/3)/κ)`. It decreases strictly
on `[a,b]`, stays positive on `[a,b)`, and is zero for `t ≥ b`. -/
public theorem_wanted earlyGrowth_negativeRate_extinction {r κ a : ℝ} (hr : r < 0) (hκ : 0 < κ)
    (x : ℝ → ℝ) (hx : IsForwardVolume (earlyGrowth r κ) a x) (hstart : 0 < x a) :
    let b := a + 3 / |r| * Real.log (1 + |r| * (x a) ^ (1 / 3 : ℝ) / κ)
    a < b ∧ StrictAntiOn x (Icc a b) ∧ (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ≥ b, x t = 0

/-- Theorem 4.1(ii): suppose `r,κ,x(a) > 0` and `x` is a nonnegative forward solution.
If `x(a) < (κ/r)³`, it decreases strictly to zero in finite time and stays there. At equality
it stays constant, and if `x(a) > (κ/r)³` it increases strictly on `[a,∞)`. -/
public theorem_wanted earlyGrowth_positiveRate_threshold {r κ a : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (x : ℝ → ℝ) (hx : IsForwardVolume (earlyGrowth r κ) a x) (hstart : 0 < x a) :
    let vStar := (κ / r) ^ 3
    (x a < vStar → ∃ b > a, StrictAntiOn x (Icc a b) ∧
      (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ≥ b, x t = 0) ∧
    (x a = vStar → ∀ t ≥ a, x t = vStar) ∧
    (vStar < x a → StrictMonoOn x (Ici a))

/-- The state identity in Theorem 4.4, including IVP existence for every admissible control.
For fixed initial value `v₀` the explicit integrated profile is an absolutely continuous
solution, and every other solution for that control and initial value agrees with it on
`[0,T]`. In particular the actual terminal state is `terminalVolume T v₀ ψ u`. -/
public theorem_wanted controlledVolume_terminal {T cap budget : ℝ} (hT : 0 < T)
    (v₀ : ℝ) {u ψ : ℝ → ℝ} (hu : AdmissibleControl T cap budget u)
    (hψ : ContinuousOn ψ (Icc 0 T)) :
    let φ := fun t ↦ terminalVolume t v₀ ψ u
    IsControlledState T v₀ ψ u φ ∧ ∀ x, IsControlledState T v₀ ψ u x → EqOn x φ (Icc 0 T)

/-- Theorem 4.4: each feasible state-control pair minimizing the *actual* terminal state at
a common positive initial value has a nonnegative threshold. Strict superlevel and sublevel
conditions hold almost everywhere on the time interval. Ties retain the box and budget
constraints. A positive threshold requires budget exhaustion. The preceding IVP statement
supplies a state for every admissible competitor; no optimizer existence is assumed here
beyond the given minimizing pair. -/
public theorem_wanted minimizingControl_threshold {T cap budget v₀ α β τ : ℝ}
    (hT : 0 < T) (hcap : 0 < cap) (hbudget : 0 < budget) (hv : 0 < v₀)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hτ : 0 < τ)
    (hψ : ∀ t ∈ Icc 0 T, 0 ≤ sensitivity α β τ t)
    (u x : ℝ → ℝ) (hu : AdmissibleControl T cap budget u)
    (hx : IsControlledState T v₀ (sensitivity α β τ) u x)
    (hmin : ∀ w y, AdmissibleControl T cap budget w →
      IsControlledState T v₀ (sensitivity α β τ) w y → x T ≤ y T) :
    ∃ c ≥ 0, (0 < c → (∫ t in Icc 0 T, u t) = budget) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (c < sensitivity α β τ t → u t = cap) ∧ (sensitivity α β τ t < c → u t = 0)

end WantedExt.Biology.CancerGenomics.GompertzSurfaceDynamicsWanted
