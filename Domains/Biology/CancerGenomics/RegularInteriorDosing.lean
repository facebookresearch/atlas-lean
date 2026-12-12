/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.ThreeRegimeDosing
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.Linarith

/-!
# Regular interior dosing arcs under Michaelis–Menten saturation

Pointwise minimization with positive exposure weights and nonnegative dose bounds,
strict interiority on each channel's open time interval, and continuity of the switching
potentials imply negative potentials, the explicit square-root doses, stationarity,
strictly positive second derivatives, and continuity of the doses.

The private `interior_channel` identifies
an admissible minimizer using `Real.isMinOn_saturating_iff`, excludes the boundary
regimes by strict interiority, and applies `Real.saturatingArgmin_interior`.
Continuity follows by composing `Real.continuous_saturatingArgmin` with each potential.

## Main results

* `regular_interior_dosing_arcs`
  establishes these conclusions for chemotherapy and immunotherapy independently.

Sources: Bereket Sitotaw Kidane, Md Samiul Haque Motayed, and Shuo Wang,
"Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with
Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B
38 (2026), 280–302, https://doi.org/10.3934/dcdsb.2026072;
arXiv:2609.11213, https://doi.org/10.48550/arXiv.2609.11213,
Section 3 ("Implications for optimal-control structure" and "Structural contrast:
control-affine vs. saturating pharmacodynamics"). Locators refer to the arXiv version.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.RegularInteriorDosing

open Domains.Biology.CancerGenomics.ThreeRegimeDosing

private theorem interior_channel (a φ m w : ℝ) (ha : 0 < a) (hm : 0 ≤ m)
    (hmin : IsMinOn (channelObjective a φ) (Set.Icc 0 m) w)
    (hw : w ∈ Set.Ioo 0 m) :
    w = Real.saturatingArgmin a φ m ∧ φ < 0 ∧
      w = -1 + Real.sqrt (-φ / a) ∧
      HasDerivAt (channelObjective a φ) 0 w ∧
      0 < deriv (deriv (channelObjective a φ)) w := by
  have hf : channelObjective a φ = fun u ↦ a * u + φ * (u / (1 + u)) := by
    funext u
    simp only [channelObjective, mul_div_assoc]
  rw [hf] at hmin ⊢
  have heq : w = Real.saturatingArgmin a φ m :=
    (Real.isMinOn_saturating_iff ha hm ⟨hw.1.le, hw.2.le⟩).mp hmin
  have h₂ : φ < -a := lt_of_not_ge fun h ↦
    (ne_of_gt hw.1) (heq.trans (Real.saturatingArgmin_of_neg_le h))
  have h₁ : -a * (1 + m) ^ 2 < φ := lt_of_not_ge fun h ↦
    (ne_of_lt hw.2) (heq.trans (Real.saturatingArgmin_of_le ha hm h))
  obtain ⟨hformula, _, hderiv, hsecond⟩ := Real.saturatingArgmin_interior ha hm h₁ h₂
  rw [← heq] at hformula hderiv
  have hd := Real.hasDerivAt_saturating a φ (u := w) (by linarith [hw.1])
  refine ⟨heq, h₂.trans (neg_lt_zero.mpr ha), hformula, ?_, ?_⟩
  · simpa only [hderiv] using hd.differentiableAt.hasDerivAt
  · exact hsecond w (by linarith [hw.1])

/-- Regular interior dosing arcs for chemotherapy and immunotherapy with
Michaelis–Menten saturation. In the model of
`WantedExt.Biology.ThreeRegimeDosingWanted.three_regime_pointwise_minimizers`, with
exposure weights `A, B > 0` and dose bounds `uMax, vMax ≥ 0`, on any open time interval
on which an optimal control lies strictly inside its bounds — i.e. at each time the
dose minimizes its channel objective on the admissible interval (PMP pointwise
minimization of the Hamiltonian) and takes values in `(0, uMax)` (respectively
`(0, vMax)`) — the switching potential is negative, the channel objective is stationary
with strictly positive second derivative (the strict Legendre condition), and the
optimal dose is the explicit interior value `-1 + √(-Φ/A)` (respectively
`-1 + √(-Φ/B)`). Stationarity together with the strict Legendre condition determines
the control locally from `∂H/∂u = 0`, so the interval is a regular interior arc rather
than a singular one. Continuity of the switching potentials along state–costate
trajectories is the source's setting (continuous state and adjoint variables); under
it, the explicit formula yields continuously modulated dosing arcs. Zero bounds are
allowed (the interiority hypothesis is then vacuous); no sign restriction is imposed
on the switching potentials beyond the conclusion.

Sources: Bereket Sitotaw Kidane, Md Samiul Haque Motayed, and Shuo Wang,
"Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with
Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B
38 (2026), 280–302, https://doi.org/10.3934/dcdsb.2026072;
arXiv:2609.11213, https://doi.org/10.48550/arXiv.2609.11213,
Section 3 ("Implications for optimal-control structure" and "Structural contrast:
control-affine vs. saturating pharmacodynamics"). Locators refer to the arXiv version. -/
public theorem regular_interior_dosing_arcs
    (A B uMax vMax : ℝ)
    (hA : 0 < A) (hB : 0 < B) (huMax : 0 ≤ uMax) (hvMax : 0 ≤ vMax)
    (Φu Φv uStar vStar : ℝ → ℝ)
    (ut1 ut2 vt1 vt2 : ℝ)
    (hu : ∀ t ∈ Set.Ioo ut1 ut2,
      IsMinOn (channelObjective A (Φu t)) (Set.Icc 0 uMax) (uStar t) ∧
      uStar t ∈ Set.Ioo 0 uMax)
    (hv : ∀ t ∈ Set.Ioo vt1 vt2,
      IsMinOn (channelObjective B (Φv t)) (Set.Icc 0 vMax) (vStar t) ∧
      vStar t ∈ Set.Ioo 0 vMax)
    (hΦu : ContinuousOn Φu (Set.Ioo ut1 ut2))
    (hΦv : ContinuousOn Φv (Set.Ioo vt1 vt2)) :
    (∀ t ∈ Set.Ioo ut1 ut2,
      Φu t < 0 ∧
      uStar t = -1 + Real.sqrt (-Φu t / A) ∧
      HasDerivAt (channelObjective A (Φu t)) 0 (uStar t) ∧
      0 < deriv (deriv (channelObjective A (Φu t))) (uStar t)) ∧
    (∀ t ∈ Set.Ioo vt1 vt2,
      Φv t < 0 ∧
      vStar t = -1 + Real.sqrt (-Φv t / B) ∧
      HasDerivAt (channelObjective B (Φv t)) 0 (vStar t) ∧
      0 < deriv (deriv (channelObjective B (Φv t))) (vStar t)) ∧
    ContinuousOn uStar (Set.Ioo ut1 ut2) ∧
    ContinuousOn vStar (Set.Ioo vt1 vt2)
    := by
  have huFacts := fun t ht ↦ interior_channel A (Φu t) uMax (uStar t)
    hA huMax (hu t ht).1 (hu t ht).2
  have hvFacts := fun t ht ↦ interior_channel B (Φv t) vMax (vStar t)
    hB hvMax (hv t ht).1 (hv t ht).2
  refine ⟨fun t ht ↦ (huFacts t ht).2, fun t ht ↦ (hvFacts t ht).2, ?_, ?_⟩
  · exact ((Real.continuous_saturatingArgmin hA huMax).comp_continuousOn hΦu).congr
      fun t ht ↦ (huFacts t ht).1
  · exact ((Real.continuous_saturatingArgmin hB hvMax).comp_continuousOn hΦv).congr
      fun t ht ↦ (hvFacts t ht).1

end Domains.Biology.CancerGenomics.RegularInteriorDosing
