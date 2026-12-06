/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Dynamics.EquilibriumStability

@[expose] public section

namespace WantedExt.Biology.QuinticHopfWanted

open Filter Topology
open MathlibExt.Dynamics.EquilibriumStability

/-- The quintic radial normal form. -/
def radialField (lam β r : ℝ) : ℝ := -r ^ 5 + lam * r ^ 3 + β * r

/-- The derivative of the radial field with respect to amplitude. -/
def radialSlope (lam β r : ℝ) : ℝ := -5 * r ^ 4 + 3 * lam * r ^ 2 + β

/-- The two candidate squared amplitudes, before discriminant and positivity checks. -/
noncomputable def squaredAmplitude (lam β : ℝ) (outer : Bool) : ℝ :=
  (lam + (if outer then 1 else -1) * Real.sqrt (lam ^ 2 + 4 * β)) / 2

/-- The candidate outer or inner amplitude. -/
noncomputable def amplitude (lam β : ℝ) (outer : Bool) : ℝ :=
  Real.sqrt (squaredAmplitude lam β outer)

/-- A forward solution, including the right derivative at time zero. -/
def IsForwardSolution (f : ℝ → ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt r (f (r t)) (Set.Ici 0) t

/-- A radial equilibrium that is Lyapunov stable and attracts a relative neighborhood. -/
def IsAsymptoticallyStable (f : ℝ → ℝ) (a : ℝ) : Prop :=
  f a = 0 ∧ IsLyapunovStable (IsForwardSolution f) a (Set.Ici 0) ∧
    ∃ δ > 0, IsGloballyAttracting (IsForwardSolution f) a {r | 0 ≤ r ∧ |r - a| < δ}

/-- Coexistence of an asymptotically stable origin and a positive stable equilibrium. -/
def IsBistable (lam β : ℝ) : Prop :=
  IsAsymptoticallyStable (radialField lam β) 0 ∧
    ∃ a > 0, IsAsymptoticallyStable (radialField lam β) a

/-- The planar normal form with constant angular velocity, represented on the complex plane. -/
noncomputable def planarField (lam β ω₀ : ℝ) (z : ℂ) : ℂ :=
  ((β + lam * ‖z‖ ^ 2 - ‖z‖ ^ 4 : ℝ) + ω₀ * Complex.I) * z

/-- The planar trajectory associated to an amplitude and a uniformly rotating phase. -/
noncomputable def polarTrajectory (r : ℝ → ℝ) (ω₀ φ₀ t : ℝ) : ℂ :=
  (r t : ℂ) * Complex.exp (((ω₀ * t + φ₀ : ℝ) : ℂ) * Complex.I)

/-- The cubic radial normal form without saturation. -/
def cubicField (lam β r : ℝ) : ℝ := lam * r ^ 3 + β * r

/-- **Quintic Hopf normal form and its bistable window.** For constant nonzero angular
velocity, positive radial equilibria give isolated circular periodic orbits. All nonnegative
initial amplitudes have unique, bounded forward trajectories. The guarded root formula,
supercritical emergence and asymptotic scaling, subcritical bistability and exact basins,
nondegenerate fold, collapse of the inner cycle, and the numerical example describe the
amplitude phase portrait. Radial stability and attraction express orbital stability and
attraction of these circles. The cubic comparison records its unstable subcritical cycles
and divergence of its stable branch as the shape parameter approaches zero; the quintic
outer branch varies continuously through zero and supplies saturation.

The angular-velocity hypothesis makes the periodic trajectories nonconstant: at zero
angular velocity the circles consist of fixed points. For positive bifurcation parameter,
attraction to the outer cycle is on strictly positive initial amplitudes, since the origin
remains fixed. In the supercritical case the origin is still stable at the critical value;
loss of stability refers to crossing that value. The decimal values are expressed as
intervals that certify rounding to two decimal places.

Source: F. Freyer, J. A. Roberts, P. Ritter and M. Breakspear, "A canonical model of
multistability and scale-invariance in biological systems", PLoS Computational Biology
8 (2012), Results, "Bifurcations of a normal form model", Eqs. (1)–(2), Figs. 2–3,
https://doi.org/10.1371/journal.pcbi.1002634. -/
theorem_wanted quintic_hopf_phase_portrait (ω₀ : ℝ) (hω₀ : ω₀ ≠ 0) :
    (∀ lam β : ℝ, radialField lam β 0 = 0 ∧ planarField lam β ω₀ 0 = 0) ∧
    (∀ lam β r₀ : ℝ, 0 ≤ r₀ →
      (∃ r : ℝ → ℝ, IsForwardSolution (radialField lam β) r ∧ r 0 = r₀) ∧
      (∀ r s : ℝ → ℝ, IsForwardSolution (radialField lam β) r →
        IsForwardSolution (radialField lam β) s → r 0 = r₀ → s 0 = r₀ →
          ∀ t : ℝ, 0 ≤ t → r t = s t) ∧
      (∀ r : ℝ → ℝ, IsForwardSolution (radialField lam β) r → r 0 = r₀ →
        (∀ t : ℝ, 0 ≤ t → 0 ≤ r t ∧ (0 < r₀ → 0 < r t)) ∧
        (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → r t ≤ M) ∧
        ∀ φ₀ t : ℝ, 0 ≤ t → HasDerivWithinAt (polarTrajectory r ω₀ φ₀)
          (planarField lam β ω₀ (polarTrajectory r ω₀ φ₀ t)) (Set.Ici 0) t)) ∧
    (∀ lam β a : ℝ, 0 < a →
      (radialField lam β a = 0 ↔ a ^ 4 - lam * a ^ 2 - β = 0) ∧
      (radialField lam β a = 0 ↔ 0 ≤ lam ^ 2 + 4 * β ∧
        (a ^ 2 = squaredAmplitude lam β true ∨ a ^ 2 = squaredAmplitude lam β false))) ∧
    (∀ lam β : ℝ, ∀ outer : Bool,
      0 ≤ lam ^ 2 + 4 * β → 0 < squaredAmplitude lam β outer →
        0 < amplitude lam β outer ∧
        amplitude lam β outer ^ 2 = squaredAmplitude lam β outer ∧
        radialField lam β (amplitude lam β outer) = 0) ∧
    (∀ lam β a : ℝ, HasDerivAt (radialField lam β) (radialSlope lam β a) a) ∧
    (∀ lam β a : ℝ, 0 < a → radialField lam β a = 0 →
      (∃ δ > 0, ∀ b : ℝ, 0 < b → |b - a| < δ → radialField lam β b = 0 → b = a) ∧
      ∀ φ₀ : ℝ,
        (∀ t : ℝ, HasDerivAt (polarTrajectory (fun _ => a) ω₀ φ₀)
          (planarField lam β ω₀ (polarTrajectory (fun _ => a) ω₀ φ₀ t)) t) ∧
        Function.Periodic (polarTrajectory (fun _ => a) ω₀ φ₀) (2 * Real.pi / |ω₀|) ∧
        (∃ s t : ℝ, polarTrajectory (fun _ => a) ω₀ φ₀ s ≠
          polarTrajectory (fun _ => a) ω₀ φ₀ t)) ∧
    (∀ lam β : ℝ, lam < 0 → β ≤ 0 →
      IsGloballyStable (IsForwardSolution (radialField lam β)) 0 (Set.Ici 0)) ∧
    (∀ lam β : ℝ, 0 < β →
      (∀ a : ℝ, 0 < a → (radialField lam β a = 0 ↔ a = amplitude lam β true)) ∧
      0 < amplitude lam β true ∧
      radialSlope lam β (amplitude lam β true) < 0 ∧
      IsGloballyStable (IsForwardSolution (radialField lam β))
        (amplitude lam β true) (Set.Ioi 0) ∧
      ¬IsLyapunovStable (IsForwardSolution (radialField lam β)) 0 (Set.Ici 0)) ∧
    (∀ lam : ℝ, lam < 0 →
      Tendsto (fun β : ℝ => amplitude lam β true) (𝓝[Set.Ioi 0] 0) (𝓝 0) ∧
      Tendsto (fun β : ℝ => amplitude lam β true ^ 2 / (β / |lam|))
        (𝓝[Set.Ioi 0] 0) (𝓝 1)) ∧
    (∀ lam β : ℝ, 0 < lam → β < -(lam ^ 2) / 4 →
      IsGloballyStable (IsForwardSolution (radialField lam β)) 0 (Set.Ici 0) ∧
      ∀ a : ℝ, 0 < a → radialField lam β a ≠ 0) ∧
    (∀ lam β : ℝ, IsBistable lam β ↔ 0 < lam ∧ -(lam ^ 2) / 4 < β ∧ β < 0) ∧
    (∀ lam β : ℝ, 0 < lam → -(lam ^ 2) / 4 < β → β < 0 →
      0 < amplitude lam β false ∧ amplitude lam β false < amplitude lam β true ∧
      radialField lam β (amplitude lam β false) = 0 ∧
      radialField lam β (amplitude lam β true) = 0 ∧
      radialSlope lam β (amplitude lam β false) > 0 ∧
      radialSlope lam β (amplitude lam β true) < 0 ∧
      IsAsymptoticallyStable (radialField lam β) 0 ∧
      IsAsymptoticallyStable (radialField lam β) (amplitude lam β true) ∧
      ¬IsLyapunovStable (IsForwardSolution (radialField lam β))
        (amplitude lam β false) (Set.Ici 0) ∧
      ∀ r : ℝ → ℝ, IsForwardSolution (radialField lam β) r → 0 ≤ r 0 →
        (Tendsto r atTop (𝓝 0) ↔ r 0 < amplitude lam β false) ∧
        (Tendsto r atTop (𝓝 (amplitude lam β true)) ↔ amplitude lam β false < r 0) ∧
        (r 0 = amplitude lam β false → ∀ t : ℝ, 0 ≤ t → r t = amplitude lam β false)) ∧
    (∀ lam : ℝ, 0 < lam →
      let β := -(lam ^ 2) / 4
      let a := Real.sqrt (lam / 2)
      0 < a ∧ amplitude lam β false = a ∧ amplitude lam β true = a ∧
      (∀ b : ℝ, 0 < b → (radialField lam β b = 0 ↔ b = a)) ∧
      radialSlope lam β a = 0 ∧
      HasDerivAt (radialSlope lam β) (-4 * lam * a) a ∧ -4 * lam * a ≠ 0 ∧
      HasDerivAt (fun b : ℝ => radialField lam b a) a β ∧
      Tendsto (fun b : ℝ => amplitude lam b false) (𝓝[Set.Ioi β] β) (𝓝 a) ∧
      Tendsto (fun b : ℝ => amplitude lam b true) (𝓝[Set.Ioi β] β) (𝓝 a) ∧
      IsLyapunovStable (IsForwardSolution (radialField lam β)) 0 (Set.Ici 0) ∧
      ∀ r : ℝ → ℝ, IsForwardSolution (radialField lam β) r → 0 ≤ r 0 →
        (r 0 < a → Tendsto r atTop (𝓝 0)) ∧
        (a ≤ r 0 → Tendsto r atTop (𝓝 a))) ∧
    (∀ lam : ℝ, 0 < lam →
      amplitude lam 0 false = 0 ∧ amplitude lam 0 true = Real.sqrt lam ∧
      Tendsto (fun β : ℝ => amplitude lam β false) (𝓝[Set.Iio 0] 0) (𝓝 0) ∧
      Tendsto (fun β : ℝ => amplitude lam β true) (𝓝[Set.Iio 0] 0) (𝓝 (Real.sqrt lam)) ∧
      ¬IsLyapunovStable (IsForwardSolution (radialField lam 0)) 0 (Set.Ici 0) ∧
      IsGloballyStable (IsForwardSolution (radialField lam 0))
        (Real.sqrt lam) (Set.Ioi 0)) ∧
    (∀ β : ℝ, IsBistable 4 β ↔ -4 < β ∧ β < 0) ∧
    (amplitude 4 (-2) false = Real.sqrt (2 - Real.sqrt 2) ∧
      amplitude 4 (-2) true = Real.sqrt (2 + Real.sqrt 2) ∧
      (765 : ℝ) / 1000 < amplitude 4 (-2) false ∧
      amplitude 4 (-2) false < (775 : ℝ) / 1000 ∧
      (1845 : ℝ) / 1000 < amplitude 4 (-2) true ∧
      amplitude 4 (-2) true < (1855 : ℝ) / 1000) ∧
    (∀ β : ℝ, 0 < β →
      Continuous (fun lam : ℝ => amplitude lam β true) ∧
      amplitude 0 β true = Real.sqrt (Real.sqrt β)) ∧
    (∀ lam β a : ℝ, 0 < lam → 0 < a → cubicField lam β a = 0 →
      HasDerivAt (cubicField lam β) (2 * lam * a ^ 2) a ∧
      0 < 2 * lam * a ^ 2 ∧
      ¬IsLyapunovStable (IsForwardSolution (cubicField lam β)) a (Set.Ici 0)) ∧
    (∀ lam β : ℝ, lam < 0 → 0 < β →
      IsGloballyStable (IsForwardSolution (cubicField lam β))
        (Real.sqrt (-β / lam)) (Set.Ioi 0)) ∧
    (∀ β : ℝ, 0 < β →
      Tendsto (fun lam : ℝ => Real.sqrt (-β / lam)) (𝓝[Set.Iio 0] 0) atTop)

end WantedExt.Biology.QuinticHopfWanted
