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

/-- Theorem 2.1(i). Let `r > 0`, `K > 0` and `loss > 0`. Then there is `d > 0`, depending
only on `r`, `K` and `loss`, with the following property. Let `a` be a real time and let `x`
be a nonnegative forward solution of `x′ = r x log(K/x) − loss x^(2/3)` from `a`: for every
`t ≥ a`, `x(t) ≥ 0` and `x′(t) = r x(t) log(K/x(t)) − loss x(t)^(2/3)` (with value `0` at
`x(t) = 0`), with the derivative taken within `[a,∞)`, a right derivative at `t = a`. If
`0 < x(a) < d`, then there is `b` with `a < b ≤ a + 6 x(a)^(1/3)/loss` such that `x(t) > 0`
for `a ≤ t < b` and `x(t) = 0` for every `t ≥ b`. Negative drift at an arbitrary volume is
not assumed. -/
public theorem_wanted smallVolume_firstZero {r K loss : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hloss : 0 < loss) : ∃ d > 0, ∀ (a : ℝ) (x : ℝ → ℝ),
    IsForwardVolume (growth r K loss) a x → x a ∈ Ioo 0 d →
    ∃ b ∈ Ioc a (a + 6 * (x a) ^ (1 / 3 : ℝ) / loss),
      (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ∈ Ici b, x t = 0

/-- Theorem 2.1(ii). Let `r > 0`, `K > 0` and `loss > 0`. Then there is a gap `d` with
`0 < d < K`, depending only on `r`, `K` and `loss`, with the following property. Let `a` be a
real time and let `x` be a nonnegative forward solution of `x′ = r x log(K/x) − loss x^(2/3)`
from `a`: for every `t ≥ a`, `x(t) ≥ 0` and `x′(t) = r x(t) log(K/x(t)) − loss x(t)^(2/3)`
(with value `0` at `x(t) = 0`), with the derivative taken within `[a,∞)`. If `0 < x(a) < K`,
then there is a time `b ≥ a`, depending on the solution, such that `x(t) ≤ K − d` for every
`t ≥ b`. -/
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

/-- Theorem 4.1, equation (4.2). Let `r ≠ 0`, `κ ≥ 0`, `v₀ > 0` and let `a` be a real time.
Write `rootProfile(r, κ, v₀, s) = (v₀^(1/3) − κ/r) exp(rs/3) + κ/r` and define the shifted
profile `φ(t) = (max(0, rootProfile(r, κ, v₀, t − a)))³`. Then `φ(a) = v₀`, and `φ` is a
nonnegative forward solution of `x′ = r x − κ x^(2/3)` from `a`: for every `t ≥ a`,
`φ(t) ≥ 0` and `φ′(t) = r φ(t) − κ φ(t)^(2/3)`, with the derivative taken within `[a,∞)`,
including at any time where `φ` first reaches zero. Moreover, every nonnegative forward
solution `x` of `x′ = r x − κ x^(2/3)` from `a` with `x(a) = v₀` satisfies `x(t) = φ(t)` for
every `t ≥ a`; nothing is claimed before `a`. Zero surface loss `κ = 0` is allowed, as in
Table 1. Finite extinction, Theorem 4.1(i) and (ii), is stated separately with `κ > 0`. -/
public theorem_wanted earlyGrowth_absorbedProfile {r κ v₀ : ℝ} (hr : r ≠ 0) (hκ : 0 ≤ κ)
    (hv₀ : 0 < v₀) (a : ℝ) :
    let φ := fun t : ℝ ↦ (max 0 (rootProfile r κ v₀ (t - a))) ^ 3
    φ a = v₀ ∧ IsForwardVolume (earlyGrowth r κ) a φ ∧
      ∀ x, x a = v₀ → IsForwardVolume (earlyGrowth r κ) a x → EqOn x φ (Ici a)

/-- Theorem 4.1(i). Let `r < 0`, `κ > 0`, let `a` be a real time and let `x` be a nonnegative
forward solution of `x′ = r x − κ x^(2/3)` from `a`: for every `t ≥ a`, `x(t) ≥ 0` and
`x′(t) = r x(t) − κ x(t)^(2/3)`, with the derivative taken within `[a,∞)`. Suppose `x(a) > 0`
and put `b = a + (3/|r|) log(1 + |r| x(a)^(1/3)/κ)`. Then `a < b`, `x` is strictly decreasing
on `[a,b]`, `x(t) > 0` for `a ≤ t < b`, and `x(t) = 0` for every `t ≥ b`. -/
public theorem_wanted earlyGrowth_negativeRate_extinction {r κ a : ℝ} (hr : r < 0) (hκ : 0 < κ)
    (x : ℝ → ℝ) (hx : IsForwardVolume (earlyGrowth r κ) a x) (hstart : 0 < x a) :
    let b := a + 3 / |r| * Real.log (1 + |r| * (x a) ^ (1 / 3 : ℝ) / κ)
    a < b ∧ StrictAntiOn x (Icc a b) ∧ (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ≥ b, x t = 0

/-- Theorem 4.1(ii). Let `r > 0`, `κ > 0`, let `a` be a real time and let `x` be a nonnegative
forward solution of `x′ = r x − κ x^(2/3)` from `a`: for every `t ≥ a`, `x(t) ≥ 0` and
`x′(t) = r x(t) − κ x(t)^(2/3)`, with the derivative taken within `[a,∞)`. Suppose `x(a) > 0`
and put `v* = (κ/r)³`. If `x(a) < v*`, then there is `b > a` such that `x` is strictly
decreasing on `[a,b]`, `x(t) > 0` for `a ≤ t < b`, and `x(t) = 0` for every `t ≥ b`. If
`x(a) = v*`, then `x(t) = v*` for every `t ≥ a`. If `x(a) > v*`, then `x` is strictly
increasing on `[a,∞)`. -/
public theorem_wanted earlyGrowth_positiveRate_threshold {r κ a : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (x : ℝ → ℝ) (hx : IsForwardVolume (earlyGrowth r κ) a x) (hstart : 0 < x a) :
    let vStar := (κ / r) ^ 3
    (x a < vStar → ∃ b > a, StrictAntiOn x (Icc a b) ∧
      (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ≥ b, x t = 0) ∧
    (x a = vStar → ∀ t ≥ a, x t = vStar) ∧
    (vStar < x a → StrictMonoOn x (Ici a))

/-- The state identity in Theorem 4.4, with existence and uniqueness. Let `T > 0`, let `v₀` be
any real initial value, let `ψ` be continuous on `[0,T]`, and let `u` be admissible: `u` is
integrable on `[0,T]`, `0 ≤ u(t) ≤ cap` for almost every `t ∈ [0,T]`, and
`∫_[0,T] u(t) dt ≤ budget`. Then the profile `φ(t) = v₀ exp(−∫_[0,t] ψ(s)u(s) ds)`, with the
Lebesgue integral over `[0,t]`, is a controlled state: `φ(0) = v₀`, `φ` is absolutely
continuous on `[0,T]`, and `φ′(t) = −ψ(t)u(t)φ(t)` for almost every `t ∈ [0,T]`. Every path
`x` with `x(0) = v₀` that is absolutely continuous on `[0,T]` and satisfies
`x′(t) = −ψ(t)u(t)x(t)` for almost every `t ∈ [0,T]` agrees with `φ` on `[0,T]`. In
particular its terminal state is `x(T) = terminalVolume T v₀ ψ u = v₀ exp(−∫_[0,T] ψu)`. -/
public theorem_wanted controlledVolume_terminal {T cap budget : ℝ} (hT : 0 < T)
    (v₀ : ℝ) {u ψ : ℝ → ℝ} (hu : AdmissibleControl T cap budget u)
    (hψ : ContinuousOn ψ (Icc 0 T)) :
    let φ := fun t ↦ terminalVolume t v₀ ψ u
    IsControlledState T v₀ ψ u φ ∧ ∀ x, IsControlledState T v₀ ψ u x → EqOn x φ (Icc 0 T)

/-- Theorem 4.4, threshold form of a minimizing control. Let `T > 0`, `cap > 0`,
`budget > 0` and `v₀ > 0`. Let the sensitivity be `ψ(t) = α + β sin(2πt/τ)` with `α ≥ 0`,
`β ≥ 0` and `τ > 0`, and assume `ψ(t) ≥ 0` for every `t ∈ [0,T]`. Call a control `w`
admissible if `w` is integrable on `[0,T]`, `0 ≤ w(t) ≤ cap` for almost every `t ∈ [0,T]`,
and `∫_[0,T] w(t) dt ≤ budget`. Call `y` a state for `w` if `y(0) = v₀`, `y` is absolutely
continuous on `[0,T]`, and `y′(t) = −ψ(t)w(t)y(t)` for almost every `t ∈ [0,T]`. Let `u` be
admissible with a state `x`, and suppose that `x(T) ≤ y(T)` for every admissible `w` and
every state `y` for `w`. Then there is a threshold `c ≥ 0` such that `u = cap` almost
everywhere on `{t ∈ [0,T] : ψ(t) > c}` and `u = 0` almost everywhere on
`{t ∈ [0,T] : ψ(t) < c}`. If `c > 0`, then `∫_[0,T] u(t) dt = budget`. On the tie set
`{t ∈ [0,T] : ψ(t) = c}` only the admissibility constraints apply. The minimizing pair is
a hypothesis, not an existence claim; `controlledVolume_terminal` states that every
admissible control has a state. -/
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
