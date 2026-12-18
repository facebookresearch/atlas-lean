/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Cosmology.LocalRedshift

open Filter Set Topology Cosmology Cosmology.FLRW Cosmology.FLRW.FriedmannEquation

variable (U : FLRW) {t₀ : Time} (ht : t₀ ∈ U.I) (hH : 0 < hubbleConstant U.a t₀)

include ht hH

-- On a left interval, equal observed redshift determines the emission time uniquely.
example : ∃ t₁ < t₀, Set.InjOn (U.redshift t₀) (Ioc t₁ t₀) := by
  obtain ⟨t₁, h₁, hm⟩ := (U.redshift_local ht hH).2
  refine ⟨t₁, h₁, ?_⟩
  intro x hx y hy he
  rcases lt_trichotomy x.val y.val with h | h | h
  · exact ((hm hx hy ((Time.lt_def _ _).mpr h)).ne he.symm).elim
  · exact Time.ext h
  · exact ((hm hy hx ((Time.lt_def _ _).mpr h)).ne he).elim

-- The limit is unchanged on any path of emission times approaching the observer from below.
example {ι : Type*} {l : Filter ι} (t : ι → Time) (h : Tendsto t l (𝓝[<] t₀))
    (c : SpeedOfLight) :
    let z := U.redshift t₀
    let dL := fun u => (1 + z u) * U.a t₀ * U.transverseComovingDistance (U.comovingDistance c u t₀)
    (∀ᶠ i in l, 0 < z (t i)) ∧
      Tendsto (fun i => dL (t i) / z (t i)) l (𝓝 ((c : ℝ) / hubbleConstant U.a t₀)) := by
  exact ⟨((U.redshift_local ht hH).1.comp h).eventually self_mem_nhdsWithin,
    (U.luminosity_distance_div_redshift c ht hH).comp h⟩

-- A measurement of the limiting ratio recovers the local Hubble constant.
example (c : SpeedOfLight) (hc : (c : ℝ) ≠ 0) :
    Tendsto (fun t => (c : ℝ) * U.redshift t₀ t / ((1 + U.redshift t₀ t) * U.a t₀ *
      U.transverseComovingDistance (U.comovingDistance c t t₀)))
      (𝓝[<] t₀) (𝓝 (hubbleConstant U.a t₀)) := by
  have h := (U.luminosity_distance_div_redshift c ht hH).inv₀ (div_ne_zero hc hH.ne')
  simpa only [Pi.inv_apply, inv_div, ← mul_div_assoc, mul_div_cancel₀ _ hc] using
    h.const_mul (c : ℝ)
