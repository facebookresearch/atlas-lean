/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import PhyslibExt.Relativity.EinsteinKinematics

open Set
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics

/-- **Inertial and accelerated event coordinates.**
A real four-tuple, read as `(t, x, y, z)` or as `(η, ρ, y, z)`. -/
public abbrev RindlerEvent := ℝ × ℝ × ℝ × ℝ

public def rindlerWedge (c : SpeedOfLight) : Set RindlerEvent :=
  {p | (c : ℝ) * |p.1| < p.2.1}

public def rindlerDomain : Set RindlerEvent := {q | 0 < q.2.1}

public def rindlerMap (c : SpeedOfLight) (q : RindlerEvent) : RindlerEvent :=
  (q.2.1 * Real.sinh q.1 / c, q.2.1 * Real.cosh q.1, q.2.2.1, q.2.2.2)

public def rindlerInverse (c : SpeedOfLight) (p : RindlerEvent) : RindlerEvent :=
  (Real.artanh ((c : ℝ) * p.1 / p.2.1),
    Real.sqrt (p.2.1 ^ 2 - (c : ℝ) ^ 2 * p.1 ^ 2), p.2.2.1, p.2.2.2)

/-- **Minkowski bilinear form in coordinate time.**
For light speed `c > 0`, the form on vectors `u, v` is
`−c² u.t v.t + u.x v.x + u.y v.y + u.z v.z`. -/
public def rindlerMetric (c : SpeedOfLight) (u v : RindlerEvent) : ℝ :=
  -(c : ℝ) ^ 2 * u.1 * v.1 + u.2.1 * v.2.1 +
    u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

public def rindlerBoost (c : SpeedOfLight) (θ : ℝ) (p : RindlerEvent) : RindlerEvent :=
  (EinsteinKinematics.boostTime c ((c : ℝ) * Real.tanh θ) p.1 p.2.1,
    EinsteinKinematics.boostPosition c ((c : ℝ) * Real.tanh θ) p.1 p.2.1,
    p.2.2.1, p.2.2.2)

/-- **Future causal separation of two events.**
Events `p, q` satisfy `p.t ≤ q.t` and `g(q − p, q − p) ≤ 0`,
where `g` is the Minkowski bilinear form in coordinate time. -/
public def rindlerCausal (c : SpeedOfLight) (p q : RindlerEvent) : Prop :=
  p.1 ≤ q.1 ∧ rindlerMetric c (q - p) (q - p) ≤ 0

public structure AcceleratedChartData (c : SpeedOfLight) where
  chart : OpenPartialHomeomorph RindlerEvent RindlerEvent
  source_eq : chart.source = rindlerDomain
  target_eq : chart.target = rindlerWedge c
  map_eq : EqOn chart (rindlerMap c) rindlerDomain
  inverse_eq : EqOn chart.symm (rindlerInverse c) (rindlerWedge c)
  smooth : ContDiffOn ℝ ∞ (chart : RindlerEvent → RindlerEvent) rindlerDomain
  smooth_inverse : ContDiffOn ℝ ∞ (chart.symm : RindlerEvent → RindlerEvent) (rindlerWedge c)
  pullback_metric : ∀ q ∈ rindlerDomain, ∀ u v : RindlerEvent,
    rindlerMetric c (fderiv ℝ (chart : RindlerEvent → RindlerEvent) q u)
      (fderiv ℝ (chart : RindlerEvent → RindlerEvent) q v) =
        -q.2.1 ^ 2 * u.1 * v.1 + u.2.1 * v.2.1 +
          u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2
  observers : ∀ ρ : ℝ, 0 < ρ → ∀ y z : ℝ,
    let γ : ℝ → RindlerEvent := fun η => chart (η, ρ, y, z)
    let τ : ℝ → ℝ := fun η => ρ * η / c
    let Γ : ℝ → RindlerEvent := fun s => γ ((c : ℝ) * s / ρ)
    ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ Γ ∧ τ 0 = 0 ∧
    (∀ η : ℝ,
      0 < (deriv γ η).1 ∧ rindlerMetric c (deriv γ η) (deriv γ η) = -ρ ^ 2 ∧
      HasDerivAt τ (Real.sqrt (-rindlerMetric c (deriv γ η) (deriv γ η)) / c) η ∧
      Γ (τ η) = γ η) ∧
    (∀ s : ℝ,
      rindlerMetric c (deriv Γ s) (deriv Γ s) = -(c : ℝ) ^ 2 ∧
      Real.sqrt (rindlerMetric c (deriv (deriv Γ) s) (deriv (deriv Γ) s)) =
        (c : ℝ) ^ 2 / ρ)
  boosts : ∀ θ : ℝ,
    |(c : ℝ) * Real.tanh θ| < c ∧
    rindlerBoost c θ '' rindlerWedge c = rindlerWedge c ∧
    (∀ p : RindlerEvent,
      (c : ℝ) * (rindlerBoost c θ p).1 =
        (c : ℝ) * p.1 * Real.cosh θ - p.2.1 * Real.sinh θ ∧
      (rindlerBoost c θ p).2.1 =
        p.2.1 * Real.cosh θ - (c : ℝ) * p.1 * Real.sinh θ) ∧
    (∀ q ∈ rindlerDomain,
      rindlerBoost c θ (chart q) = chart (q.1 - θ, q.2.1, q.2.2.1, q.2.2.2))
  causality_horizons :
    (∀ (γ : ℝ → RindlerEvent) (a b : ℝ), a ≤ b →
      ContinuousOn γ (Icc a b) →
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → rindlerCausal c (γ s) (γ t)) →
      (γ a).2.1 ≤ (c : ℝ) * (γ a).1 →
      ∀ s ∈ Icc a b, γ s ∉ rindlerWedge c) ∧
    (∀ (p : RindlerEvent) (ρ : ℝ), 0 < ρ → ∀ η y z : ℝ,
      p.2.1 ≤ (c : ℝ) * p.1 → ¬rindlerCausal c p (chart (η, ρ, y, z))) ∧
    frontier {p : RindlerEvent | p.2.1 ≤ (c : ℝ) * p.1} =
      {p : RindlerEvent | p.2.1 = (c : ℝ) * p.1} ∧
    frontier (rindlerWedge c) = {p : RindlerEvent | p.2.1 = (c : ℝ) * |p.1|} ∧
    (let nFuture : RindlerEvent := (1 / (c : ℝ), 1, 0, 0)
     let nPast : RindlerEvent := (1 / (c : ℝ), -1, 0, 0)
     rindlerMetric c nFuture nFuture = 0 ∧ rindlerMetric c nPast nPast = 0 ∧
     {p : RindlerEvent | p.2.1 = (c : ℝ) * p.1} =
       {p : RindlerEvent | rindlerMetric c nFuture p = 0} ∧
     {p : RindlerEvent | p.2.1 = -(c : ℝ) * p.1} =
       {p : RindlerEvent | rindlerMetric c nPast p = 0}) ∧
    {p : RindlerEvent | p.2.1 = (c : ℝ) * p.1 ∧ 0 < p.2.1} =
      frontier (rindlerWedge c) ∩ {p : RindlerEvent | 0 < p.1} ∧
    {p : RindlerEvent | p.2.1 = -(c : ℝ) * p.1 ∧ 0 < p.2.1} =
      frontier (rindlerWedge c) ∩ {p : RindlerEvent | p.1 < 0}

/-- **Rindler coordinates of a uniformly accelerated frame.**
Fix a positive light speed `c`.
The returned chart has source `ρ > 0`, target `x > c|t|`, forward equations
`ct = ρ sinh η`, `x = ρ cosh η`, and inverse `η = artanh(ct/x)`, `ρ = √(x²-c²t²)`;
both maps leave the transverse coordinates fixed and are smooth on their open domains.
Its defining conditions include the pullback metric `-ρ² dη² + dρ² + dy² + dz²`,
future timelike fixed-ρ observers, signed proper time `τ = ρ η / c` with `τ(0) = 0`,
proper-acceleration magnitude `c² / ρ`, and the standard subluminal boost acting by
`η ↦ η - θ` at speed `c tanh θ`.

A causal curve on a closed parameter interval is continuous and every ordered pair of
its events satisfies the Minkowski endpoint cone condition, including arbitrary transverse
motion. Such a curve starting in `x ≤ ct` never enters the wedge; no event of a fixed-ρ
observer receives a causal signal from that half-space. Its boundary has null normal and
is `x = ct`. The future and past horizons are respectively `x = ct > 0` and `x = -ct > 0`;
the common edge `t = x = 0` belongs to the wedge boundary but to neither open half-plane.

Source: David Tong, *General Relativity*, §1.2.4, Eq. (1.26), for the shifted chart, accelerated
observer and metric: https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S1.html.

Source: David Tong, *General Relativity*, §6.1.2, Eqs. (6.259)–(6.260) and Fig. 43, for the right
wedge and its null boundaries: https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html. These
passages do not state the full smooth inverse, passive boost action and endpoint-curve conditions in
this form.

Source: W. Rindler, “Kruskal Space and the Uniformly Accelerated Frame”, American Journal of Physics
34 (1966), 1174–1178, for background: https://doi.org/10.1119/1.1972547. -/
public def_wanted rindler_coordinates (c : SpeedOfLight) : AcceleratedChartData c

end WantedExt.Physics
