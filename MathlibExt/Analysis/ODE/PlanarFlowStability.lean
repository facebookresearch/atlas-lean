/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Algebra.Ring.Periodic

/-!
# Stability notions for planar autonomous flows

For an autonomous vector field on `ℝ × ℝ` and a domain: periodic orbits, Lyapunov stability
tested on finite forward solution segments, global asymptotic stability, global centres and
repellors, hyperbolic saddles, and the absence of isolated periodic orbits.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.PlanarFlowStability

open Set Filter
open scoped Topology

/-- A periodic trajectory has a positive period and is nonconstant. -/
def IsPeriodicOrbit (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ))
    (γ : ℝ → ℝ × ℝ) : Prop :=
  IsIntegralCurve γ (fun _ => f) ∧ (∀ t, γ t ∈ D) ∧
    (∃ T > 0, Function.Periodic γ T) ∧ (∃ t, γ t ≠ γ 0)

/-- Lyapunov stability relative to a domain, tested on every finite forward solution segment. -/
def IsStable (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  e ∈ D ∧ f e = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ γ : ℝ → ℝ × ℝ,
    IsIntegralCurveOn γ (fun _ => f) (Icc 0 T) → MapsTo γ (Icc 0 T) D →
    dist (γ 0) e < δ → ∀ t ∈ Icc 0 T, dist (γ t) e < ε

/-- Global asymptotic stability includes forward existence, stability and attraction of every
forward solution in the domain. -/
def IsGloballyAsymptoticallyStable (f : (ℝ × ℝ) → ℝ × ℝ)
    (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  IsStable f D e ∧
    (∀ q ∈ D, ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
      IsIntegralCurveOn γ (fun _ => f) (Ici 0) ∧ MapsTo γ (Ici 0) D) ∧
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ => f) (Ici 0) →
      MapsTo γ (Ici 0) D → Tendsto γ atTop (𝓝 e)

/-- A global centre is stable in both time directions and every other point lies on a
nonconstant periodic orbit. -/
def IsGlobalCentre (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  IsStable f D e ∧ IsStable (fun q => -f q) D e ∧
    ∀ q ∈ D, q ≠ e → ∃ γ, IsPeriodicOrbit f D γ ∧ γ 0 = q

/-- A global repellor is globally asymptotically stable after reversing time. -/
def IsGlobalRepellor (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  IsGloballyAsymptoticallyStable (fun q => -f q) D e

/-- A hyperbolic saddle has a linearization with one negative and one positive real eigenvalue. -/
def IsSaddle (f : (ℝ × ℝ) → ℝ × ℝ) (e : ℝ × ℝ) : Prop :=
  f e = 0 ∧ ∃ J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), HasFDerivAt f J e ∧
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ ∃ u v : ℝ × ℝ,
      u ≠ 0 ∧ v ≠ 0 ∧ J u = a • u ∧ J v = b • v

/-- Every open neighborhood of a periodic orbit contains another whole periodic orbit. -/
def HasNoIsolatedPeriodicOrbits (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ γ, IsPeriodicOrbit f D γ → ∀ U : Set (ℝ × ℝ), IsOpen U → range γ ⊆ U →
    ∃ η, IsPeriodicOrbit f D η ∧ range η ⊆ U ∧ range η ≠ range γ

end MathlibExt.Analysis.ODE.PlanarFlowStability
