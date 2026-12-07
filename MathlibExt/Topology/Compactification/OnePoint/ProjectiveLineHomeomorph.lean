/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Topology.Compactification.OnePoint.Sphere

import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The projective line as a one-point compactification

For a nontrivially normed field `𝕜` whose closed balls are compact (`ProperSpace 𝕜`, e.g. `ℝ`
or `ℂ`), Mathlib's equivalence `OnePoint.equivProjectivization 𝕜 : OnePoint 𝕜 ≃ ℙ 𝕜 (𝕜²)`,
`t ↦ [t : 1]`, `∞ ↦ [1 : 0]`, is a homeomorphism for the one-point compactification topology on
`OnePoint 𝕜` and the quotient topology on the projective line
(`OnePoint.homeomorphProjectivization`); Mathlib has only the equivalence.

Combined with Mathlib's `onePointEquivSphereOfFinrankEq` (stereographic projection), this gives
* `Projectivization.complexProjectiveLineHomeomorphSphere`: the complex projective line `ℙ¹(ℂ)` is
  homeomorphic to the unit sphere `S²` of `ℝ³` (the Riemann sphere);
* `Projectivization.realProjectiveLineHomeomorphSphere`: the real projective line `ℙ¹(ℝ)` is
  homeomorphic to the unit circle of `ℝ²`.

In particular `ℙ 𝕜 (Fin 2 → 𝕜)` is compact and Hausdorff.

## Proof

The map `t ↦ [t : 1]` is continuous on `𝕜`, and near `∞` it equals `t ↦ [1 : t⁻¹]`, which tends to
`[1 : 0]` since `t⁻¹ → 0` as `t → ∞` (here `ProperSpace` identifies neighbourhoods of `∞` with the
complements of bounded sets). Conversely, `[v₀ : v₁] ↦ v₀ / v₁` is continuous where `v₁ ≠ 0`, and
near a point with `v₁ = 0` it is `z ↦ z⁻¹` (`0 ↦ ∞`) applied to `v₁ / v₀`, which is continuous at
`z = 0` for the same reason.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), Exercise 2.1.1
  (the identification of `ℙ¹` with `S²`, also used in Exercise 2.6.3).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Bornology Filter Topology Metric
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace OnePoint

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [DecidableEq 𝕜]

omit [DecidableEq 𝕜] in
/-- In a proper normed field, `t` tends to `∞` in `OnePoint 𝕜` as `t` leaves bounded sets. -/
private theorem tendsto_coe_cobounded :
    Tendsto ((↑) : 𝕜 → OnePoint 𝕜) (cobounded 𝕜) (𝓝 ∞) := by
  rw [cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
  exact tendsto_coe_infty

/-- The inversion `z ↦ z⁻¹`, `0 ↦ ∞`, is continuous at `0` as a map `𝕜 → OnePoint 𝕜`. -/
private theorem tendsto_inv_nhds_zero :
    Tendsto (fun z : 𝕜 => if z = 0 then (∞ : OnePoint 𝕜) else ((z⁻¹ : 𝕜) : OnePoint 𝕜))
      (𝓝 0) (𝓝 ∞) := by
  rw [← nhdsNE_sup_pure (0 : 𝕜), tendsto_sup]
  constructor
  · refine ((tendsto_coe_cobounded 𝕜).comp tendsto_inv₀_nhdsNE_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    simp [hz0]
  · refine tendsto_pure_left.2 fun s hs => ?_
    simpa using mem_of_mem_nhds hs

/-- For a proper nontrivially normed field `𝕜`, the map `OnePoint 𝕜 → ℙ 𝕜 (𝕜²)`, `t ↦ [t : 1]`,
`∞ ↦ [1 : 0]`, is continuous. -/
theorem continuous_equivProjectivization : Continuous (equivProjectivization 𝕜) := by
  have hcoe : Continuous fun t : 𝕜 => Projectivization.mk 𝕜 ![t, 1] (by simp) :=
    Projectivization.continuous_mk (by fun_prop) _
  refine continuous_iff_continuousAt.2 fun p => ?_
  induction p using OnePoint.rec with
  | infty =>
    rw [continuousAt_infty', coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
    have hinf : Continuous fun s : 𝕜 => Projectivization.mk 𝕜 ![1, s] (by simp) :=
      Projectivization.continuous_mk (by fun_prop) _
    have h := (hinf.tendsto 0).comp (tendsto_inv₀_cobounded (α := 𝕜))
    refine h.congr' ?_
    filter_upwards [(tendsto_inv₀_cobounded' (α := 𝕜)).eventually self_mem_nhdsWithin]
      with t ht
    have ht0 : t ≠ 0 := by simpa using ht
    simp only [Function.comp_apply, equivProjectivization_apply_coe]
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨t⁻¹, by ext i; fin_cases i <;> simp [ht0]⟩
  | coe t =>
    rw [continuousAt_coe]
    exact hcoe.continuousAt

/-- For a proper nontrivially normed field `𝕜`, the map `ℙ 𝕜 (𝕜²) → OnePoint 𝕜`,
`[v₀ : v₁] ↦ v₀ / v₁` (`∞` if `v₁ = 0`), is continuous. -/
theorem continuous_equivProjectivization_symm : Continuous (equivProjectivization 𝕜).symm := by
  rw [Projectivization.continuous_iff]
  set h : {v : Fin 2 → 𝕜 // v ≠ 0} → OnePoint 𝕜 := fun u =>
    if u.1 1 = 0 then ∞ else (((u.1 1)⁻¹ * u.1 0 : 𝕜) : OnePoint 𝕜)
  have hh : (equivProjectivization 𝕜).symm ∘ Projectivization.mk' 𝕜 = h := by
    funext u
    simp [h, Projectivization.mk'_eq_mk]
  rw [hh]
  have hc : ∀ i, Continuous fun u : {v : Fin 2 → 𝕜 // v ≠ 0} => u.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun u => ?_
  by_cases hu : u.1 1 = 0
  · -- Near a point with `u₁ = 0`, `h` is the inversion applied to `u₁ / u₀`.
    have hu0 : u.1 0 ≠ 0 := fun h0 => u.2 (funext fun i => by fin_cases i <;> simp_all)
    have hq : ContinuousAt (fun w : {v : Fin 2 → 𝕜 // v ≠ 0} => w.1 1 / w.1 0) u :=
      ((hc 1).continuousAt).div ((hc 0).continuousAt) hu0
    have hq' : Tendsto (fun w : {v : Fin 2 → 𝕜 // v ≠ 0} => w.1 1 / w.1 0) (𝓝 u) (𝓝 0) := by
      have := hq.tendsto
      rwa [show u.1 1 / u.1 0 = 0 by simp [hu]] at this
    have ht := (tendsto_inv_nhds_zero 𝕜).comp hq'
    have hne : ∀ᶠ w in 𝓝 u, w.1 0 ≠ 0 := (hc 0).continuousAt.eventually_ne hu0
    refine ContinuousAt.congr (f := fun w => if w.1 1 / w.1 0 = 0 then ∞
      else (((w.1 1 / w.1 0)⁻¹ : 𝕜) : OnePoint 𝕜)) ?_ ?_
    · change Tendsto _ (𝓝 u) (𝓝 (if u.1 1 / u.1 0 = 0 then ∞ else _))
      simp only [hu, zero_div, ↓reduceIte]
      exact ht
    · filter_upwards [hne] with w hw
      by_cases hw1 : w.1 1 = 0
      · simp [h, hw1]
      · simp [h, hw1, hw, div_eq_inv_mul]
  · -- Near a point with `u₁ ≠ 0`, `h` is `w ↦ w₁⁻¹ w₀`.
    have hne : ∀ᶠ w in 𝓝 u, w.1 1 ≠ 0 := (hc 1).continuousAt.eventually_ne hu
    have hcont : ContinuousAt (fun w : {v : Fin 2 → 𝕜 // v ≠ 0} =>
        (((w.1 1)⁻¹ * w.1 0 : 𝕜) : OnePoint 𝕜)) u :=
      continuous_coe.continuousAt.comp
        ((((hc 1).continuousAt).inv₀ hu).mul (hc 0).continuousAt)
    refine hcont.congr ?_
    filter_upwards [hne] with w hw
    simp [h, hw]

/-- **The projective line is the one-point compactification.** For a proper nontrivially normed
field `𝕜` (e.g. `ℝ` or `ℂ`), the equivalence `t ↦ [t : 1]`, `∞ ↦ [1 : 0]` between `OnePoint 𝕜`
and the projective line `ℙ 𝕜 (Fin 2 → 𝕜)` is a homeomorphism. -/
def homeomorphProjectivization : OnePoint 𝕜 ≃ₜ ℙ 𝕜 (Fin 2 → 𝕜) where
  toEquiv := equivProjectivization 𝕜
  continuous_toFun := continuous_equivProjectivization 𝕜
  continuous_invFun := continuous_equivProjectivization_symm 𝕜

@[simp]
theorem coe_homeomorphProjectivization :
    ⇑(homeomorphProjectivization 𝕜) = equivProjectivization 𝕜 :=
  rfl

@[simp]
theorem homeomorphProjectivization_toEquiv :
    (homeomorphProjectivization 𝕜).toEquiv = equivProjectivization 𝕜 :=
  rfl

end OnePoint

namespace Projectivization

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

/-- The projective line over a proper nontrivially normed field is compact. -/
instance compactSpace_fin_two : CompactSpace (ℙ 𝕜 (Fin 2 → 𝕜)) := by
  classical
  exact (OnePoint.homeomorphProjectivization 𝕜).compactSpace

/-- The projective line over a proper nontrivially normed field is Hausdorff. -/
instance t2Space_fin_two : T2Space (ℙ 𝕜 (Fin 2 → 𝕜)) := by
  classical
  exact (OnePoint.homeomorphProjectivization 𝕜).symm.isEmbedding.t2Space

/-- **The complex projective line is the Riemann sphere `S²`.** `ℙ¹(ℂ)` is homeomorphic to the
unit sphere of `ℝ³`, through `OnePoint ℂ` and stereographic projection. -/
def complexProjectiveLineHomeomorphSphere :
    ℙ ℂ (Fin 2 → ℂ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  classical
  exact (OnePoint.homeomorphProjectivization ℂ).symm.trans
    (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex]))

/-- **The real projective line is a circle.** `ℙ¹(ℝ)` is homeomorphic to the unit circle of `ℝ²`,
through `OnePoint ℝ` and stereographic projection. -/
def realProjectiveLineHomeomorphSphere :
    ℙ ℝ (Fin 2 → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  classical
  exact (OnePoint.homeomorphProjectivization ℝ).symm.trans
    (onePointEquivSphereOfFinrankEq (by simp))

end Projectivization
