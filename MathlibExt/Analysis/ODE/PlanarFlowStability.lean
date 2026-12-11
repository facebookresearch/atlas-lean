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
The definitions are stated relative to the domain `D`; testing stability on finite forward
segments is this module's own formulation.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.PlanarFlowStability

open Set Filter
open scoped Topology

/-- A periodic orbit of the autonomous field `f` in `D`: `γ` is an integral curve of `f` on all
of `ℝ`, takes its values in `D`, is periodic with some period `T > 0`, and is not constant
(`γ t ≠ γ 0` for some `t`). -/
def IsPeriodicOrbit (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ))
    (γ : ℝ → ℝ × ℝ) : Prop :=
  IsIntegralCurve γ (fun _ => f) ∧ (∀ t, γ t ∈ D) ∧
    (∃ T > 0, Function.Periodic γ T) ∧ (∃ t, γ t ≠ γ 0)

/-- Lyapunov stability of `e` relative to `D`: `e ∈ D`, `f e = 0`, and for every `ε > 0` there is
`δ > 0` such that, for every `T ≥ 0`, every integral curve `γ` of `f` on `[0, T]` that stays in
`D` on `[0, T]` and starts within `δ` of `e` stays within `ε` of `e` on `[0, T]`. Testing every
finite forward segment, instead of solutions on all of `[0, ∞)`, is this module's own
formulation. -/
def IsStable (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  e ∈ D ∧ f e = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ γ : ℝ → ℝ × ℝ,
    IsIntegralCurveOn γ (fun _ => f) (Icc 0 T) → MapsTo γ (Icc 0 T) D →
    dist (γ 0) e < δ → ∀ t ∈ Icc 0 T, dist (γ t) e < ε

/-- Global asymptotic stability of `e` relative to `D`: `IsStable f D e`; every `q ∈ D` is the
initial point `γ 0` of an integral curve `γ` of `f` on `[0, ∞)` that stays in `D` there; and
every integral curve of `f` on `[0, ∞)` that stays in `D` there tends to `e` as `t → ∞`. -/
def IsGloballyAsymptoticallyStable (f : (ℝ × ℝ) → ℝ × ℝ)
    (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  IsStable f D e ∧
    (∀ q ∈ D, ∃ γ : ℝ → ℝ × ℝ, γ 0 = q ∧
      IsIntegralCurveOn γ (fun _ => f) (Ici 0) ∧ MapsTo γ (Ici 0) D) ∧
    ∀ γ : ℝ → ℝ × ℝ, IsIntegralCurveOn γ (fun _ => f) (Ici 0) →
      MapsTo γ (Ici 0) D → Tendsto γ atTop (𝓝 e)

/-- `e` is a global centre of `f` in `D`: `IsStable f D e` and `IsStable (fun q => -f q) D e`,
and every `q ∈ D` with `q ≠ e` is the initial point `γ 0` of a periodic orbit `γ` of `f` in `D`
(`IsPeriodicOrbit f D γ`). -/
def IsGlobalCentre (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  IsStable f D e ∧ IsStable (fun q => -f q) D e ∧
    ∀ q ∈ D, q ≠ e → ∃ γ, IsPeriodicOrbit f D γ ∧ γ 0 = q

/-- `e` is a global repellor of `f` in `D`: it is globally asymptotically stable in `D` for the
reversed field, `IsGloballyAsymptoticallyStable (fun q => -f q) D e`. -/
def IsGlobalRepellor (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) : Prop :=
  IsGloballyAsymptoticallyStable (fun q => -f q) D e

/-- `e` is a hyperbolic saddle of `f`: `f e = 0`, and `f` has a derivative `J` at `e`
(`HasFDerivAt f J e`) with nonzero vectors `u`, `v` and reals `a < 0 < b` such that
`J u = a • u` and `J v = b • v`. -/
def IsSaddle (f : (ℝ × ℝ) → ℝ × ℝ) (e : ℝ × ℝ) : Prop :=
  f e = 0 ∧ ∃ J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), HasFDerivAt f J e ∧
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ ∃ u v : ℝ × ℝ,
      u ≠ 0 ∧ v ≠ 0 ∧ J u = a • u ∧ J v = b • v

/-- No periodic orbit of `f` in `D` is isolated: for every `γ` with `IsPeriodicOrbit f D γ` and
every open set `U` containing the range of `γ`, there is `η` with `IsPeriodicOrbit f D η` whose
range lies in `U` and differs from the range of `γ`. -/
def HasNoIsolatedPeriodicOrbits (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ γ, IsPeriodicOrbit f D γ → ∀ U : Set (ℝ × ℝ), IsOpen U → range γ ⊆ U →
    ∃ η, IsPeriodicOrbit f D η ∧ range η ⊆ U ∧ range η ≠ range γ

end MathlibExt.Analysis.ODE.PlanarFlowStability
