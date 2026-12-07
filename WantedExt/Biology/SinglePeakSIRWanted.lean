/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Single-peak dynamics of SIR epidemics with state-dependent contact rates

The threshold dichotomy of Alutto, Como and Fagnani for feedback SIR solutions.
-/

@[expose] public section

namespace WantedExt.Biology.SinglePeakSIRWanted

open Filter Set
open scoped Topology

/-- The projection of the SIR simplex onto the susceptible and infected coordinates. -/
def contactDomain : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- `(x, y, z)` solves the feedback SIR equations `x' = -x y f(x, y)`, `y' = x y f(x, y) - γ y`,
`z' = γ y`, with contact rate `f` and recovery rate `γ`, at every time `t ≥ 0`, with derivatives
taken within `[0, ∞)` (a right derivative at `t = 0`). -/
def IsFeedbackSolution (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt x (-(x t * y t * f (x t, y t))) (Ici 0) t ∧
    HasDerivWithinAt y (x t * y t * f (x t, y t) - γ * y t) (Ici 0) t ∧
    HasDerivWithinAt z (γ * y t) (Ici 0) t

/-- A normalized constant-contact SIR solution also solves the feedback equations. -/
theorem isFeedbackSolution_of_isSolution (β γ : ℝ) (x y z : ℝ → ℝ)
    (h : MathlibExt.Biology.Epidemiology.SIR.IsSolution β γ 1 x y z) :
    IsFeedbackSolution (fun _ => β) γ x y z := by
  intro t ht
  refine ⟨?_, ?_, (h.hasDerivAt_removed t ht).hasDerivWithinAt⟩
  · simpa only [div_one, mul_comm, mul_left_comm, mul_assoc] using
      (h.hasDerivAt_susceptible t ht).hasDerivWithinAt (s := Ici 0)
  · simpa only [div_one, mul_comm, mul_left_comm, mul_assoc] using
      (h.hasDerivAt_infected t ht).hasDerivWithinAt (s := Ici 0)

/-- The effective reproduction number `R(t) = x(t) f(x(t), y(t)) / γ`. -/
noncomputable def effectiveR (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t * f (x t, y t) / γ

/-- **Single-peak dynamics of feedback SIR epidemics.** For a recovery rate `γ > 0` and a
nonnegative `C¹` contact rate whose susceptible-coordinate partial derivative is
nonnegative, a solution in the simplex
with `R(0) < 1` stays subcritical and its infected fraction decreases monotonically to zero.
If `R(0) > 1` and the initial infected fraction is positive, there is a positive peak time:
the infected fraction increases on the closed interval up to the peak and decreases on the
closed half-line thereafter, tending to zero.

For constant contact rate `β > 0`, initial state `(1 - ε, ε, 0)` with `ε > 0` and
`ρ = γ / β < 1 - ε`, the maximum infected fraction is
`1 - ρ + ρ * Real.log ρ - ρ * Real.log (1 - ε)`: it bounds infection at all nonnegative
times and is attained at a positive time. The condition `ε > 0` is the positive initial
infection assumption of Theorem 1(ii), specialized in Remark 1.

Regularity is expressed within the projected simplex `contactDomain`; the partial derivative
is correspondingly `fderivWithin ℝ f contactDomain p (1, 0)`, including at its boundary.
Monotonicity is non-strict, allowing zero initial infection in the subcritical branch.

Source: M. Alutto, G. Como and F. Fagnani, "On SIR epidemic models with feedback-controlled
interactions and network effects", arXiv:2105.01538, Section 2, Proposition 1, Theorem 1 and
Remark 1, https://doi.org/10.48550/arXiv.2105.01538; published in CDC 2021, pp. 5562–5567,
https://doi.org/10.1109/CDC45484.2021.9683007. -/
theorem_wanted single_peak_dynamics (f : ℝ × ℝ → ℝ) (γ : ℝ) (x y z : ℝ → ℝ)
    (hγ : 0 < γ)
    (hf : ContDiffOn ℝ 1 f contactDomain)
    (hf_nonneg : ∀ p ∈ contactDomain, 0 ≤ f p)
    (hf_x : ∀ p ∈ contactDomain, 0 ≤ fderivWithin ℝ f contactDomain p (1, 0))
    (hsol : IsFeedbackSolution f γ x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1) :
    (effectiveR f γ x y 0 < 1 →
      (∀ t, 0 ≤ t → effectiveR f γ x y t < 1) ∧
        AntitoneOn y (Ici 0) ∧ Tendsto y atTop (𝓝 0)) ∧
    (1 < effectiveR f γ x y 0 → 0 < y 0 →
      ∃ tPeak : ℝ, 0 < tPeak ∧ MonotoneOn y (Icc 0 tPeak) ∧
        AntitoneOn y (Ici tPeak) ∧ Tendsto y atTop (𝓝 0)) ∧
    (∀ β ε : ℝ, f = (fun _ => β) → 0 < β →
      x 0 = 1 - ε → y 0 = ε → z 0 = 0 → 0 < ε → γ / β < 1 - ε →
      ∃ tPeak : ℝ, 0 < tPeak ∧
        (∀ t, 0 ≤ t → y t ≤
          1 - γ / β + (γ / β) * Real.log (γ / β) - (γ / β) * Real.log (1 - ε)) ∧
        y tPeak =
          1 - γ / β + (γ / β) * Real.log (γ / β) - (γ / β) * Real.log (1 - ε))

end WantedExt.Biology.SinglePeakSIRWanted
