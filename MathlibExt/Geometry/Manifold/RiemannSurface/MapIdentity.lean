/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.RiemannSurface.Multiplicity

/-!
# Identity theorem for holomorphic maps between one-dimensional complex manifolds

Let `X` and `Y` be one-dimensional complex manifolds (`ChartedSpace ℂ` with
`IsManifold 𝓘(ℂ) 1`), `X` preconnected and `Y` Hausdorff.

## Main results

* `RiemannSurface.eq_of_frequently_eq`: two holomorphic maps `f g : X → Y` that agree at points
  accumulating at some `p : X` (`∃ᶠ x in 𝓝[≠] p, f x = g x`) are equal.
* `RiemannSurface.eq_of_eqOn_of_isOpen`: two holomorphic maps `f g : X → Y` that agree on a
  nonempty open set are equal.

ATLAS's `MDifferentiable.eq_of_eqOn_of_isOpen` proves the second statement for holomorphic maps
from a connected complex manifold of any dimension to a complex normed space. Here the source is
one-dimensional, but the target is any Hausdorff one-dimensional complex manifold, and agreement on
a set with an accumulation point suffices.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, AMS, 1995, Chapter II, Proposition 3.10
  (stated there without proof).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {f g : X → Y}

/-- Holomorphic maps agreeing at points accumulating at `p` agree near `p`. -/
private lemma eventually_eq_of_frequently_eq {p : X}
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hg : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x) (hfg : f p = g p)
    (h : ∃ᶠ x in 𝓝[≠] p, f x = g x) : ∀ᶠ x in 𝓝 p, f x = g x := by
  have hp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hfp : f p ∈ (chartAt ℂ (f p)).source := mem_chart_source ℂ (f p)
  have hgp : g p ∈ (chartAt ℂ (f p)).source := hfg ▸ hfp
  have hX : chartAt ℂ p ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) p
  have hY : chartAt ℂ (f p) ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (f p)
  have hF := analyticAt_comp_comp_symm hX hY hp hfp hf
  have hG := analyticAt_comp_comp_symm hX hY hp hgp hg
  have hfreq : ∃ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) z =
        (chartAt ℂ (f p) ∘ g ∘ (chartAt ℂ p).symm) z := by
    refine (tendsto_chartAt_nhdsNE p).frequently ?_
    refine (h.and_eventually (nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds hp))).mono ?_
    rintro x ⟨hx, hxs⟩
    simp [(chartAt ℂ p).left_inv hxs, hx]
  have hev := ((chartAt ℂ p).continuousAt hp).eventually
    ((hF.frequently_eq_iff_eventually_eq hG).mp hfreq)
  filter_upwards [hev, hf.self_of_nhds.continuousAt.preimage_mem_nhds
      ((chartAt ℂ (f p)).open_source.mem_nhds hfp),
    hg.self_of_nhds.continuousAt.preimage_mem_nhds ((chartAt ℂ (f p)).open_source.mem_nhds hgp),
    (chartAt ℂ p).open_source.mem_nhds hp] with x hx hxf hxg hxs
  simp only [Function.comp_apply, (chartAt ℂ p).left_inv hxs] at hx
  exact (chartAt ℂ (f p)).injOn hxf hxg hx

omit [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] in
/-- Continuous maps to a Hausdorff space agreeing at points accumulating at `p` agree at `p`. -/
private lemma eq_of_frequently_eq_of_continuousAt [T2Space Y] {p : X} (hfc : ContinuousAt f p)
    (hgc : ContinuousAt g p) (h : ∃ᶠ x in 𝓝[≠] p, f x = g x) : f p = g p := by
  have := frequently_iff_neBot.mp h
  have hle : 𝓝[≠] p ⊓ 𝓟 {x | f x = g x} ≤ 𝓝 p := inf_le_left.trans nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hfc.mono_left hle) ((hgc.mono_left hle).congr' ?_)
  exact eventually_inf_principal.mpr (Eventually.of_forall fun x hx ↦ hx.symm)

/-- **Identity theorem for holomorphic maps.** Let `X` be preconnected and `Y` Hausdorff, and let
`f g : X → Y` be holomorphic. If `f` and `g` agree at points accumulating at some `p : X`, that is
`∃ᶠ x in 𝓝[≠] p, f x = g x`, then `f = g`. -/
theorem eq_of_frequently_eq [PreconnectedSpace X] [T2Space Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) {p : X}
    (h : ∃ᶠ x in 𝓝[≠] p, f x = g x) : f = g := by
  have key : ∀ q : X, (∃ᶠ x in 𝓝[≠] q, f x = g x) → ∀ᶠ x in 𝓝 q, f x = g x := fun q hq ↦
    eventually_eq_of_frequently_eq (Eventually.of_forall hf) (Eventually.of_forall hg)
      (eq_of_frequently_eq_of_continuousAt (hf q).continuousAt (hg q).continuousAt hq) hq
  set A : Set X := {x | ∀ᶠ y in 𝓝 x, f y = g y}
  have hAo : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hAc : IsClosed A := by
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    by_contra hxA
    refine hxA (key x (frequently_iff.mpr fun {U} hU ↦ ?_))
    obtain ⟨V, hVo, hxV, hVU⟩ := mem_nhdsWithin.mp hU
    obtain ⟨a, haV, haA⟩ := mem_closure_iff.mp hx V hVo hxV
    have hax : a ≠ x := fun hax ↦ hxA (hax ▸ haA)
    exact ⟨a, hVU ⟨haV, hax⟩, haA.self_of_nhds⟩
  have hA : A = univ := IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨p, key p h⟩
  funext x
  exact (hA ▸ mem_univ x : x ∈ A).self_of_nhds

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A one-dimensional complex manifold has no isolated points. -/
private lemma nhdsNE_neBot (p : X) : (𝓝[≠] p).NeBot := by
  have hp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hz : chartAt ℂ p p ∈ (chartAt ℂ p).target := (chartAt ℂ p).map_source hp
  have hsymm : (chartAt ℂ p).symm (chartAt ℂ p p) = p := (chartAt ℂ p).left_inv hp
  have ht : Tendsto (chartAt ℂ p).symm (𝓝[≠] (chartAt ℂ p p)) (𝓝[≠] p) := by
    have hc := ((chartAt ℂ p).continuousAt_symm hz).mono_left
      (nhdsWithin_le_nhds (s := {chartAt ℂ p p}ᶜ))
    rw [hsymm] at hc
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc ?_
    filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds hz),
      self_mem_nhdsWithin] with z hzt hzp
    intro h
    exact hzp ((chartAt ℂ p).symm.injOn hzt hz (h.trans hsymm.symm))
  exact ht.neBot

/-- **Identity theorem on open sets.** Let `X` be preconnected and `Y` Hausdorff, and let
`f g : X → Y` be holomorphic. If `f` and `g` agree on a nonempty open set `U`, then `f = g`. -/
theorem eq_of_eqOn_of_isOpen [PreconnectedSpace X] [T2Space Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) (hfg : EqOn f g U) : f = g := by
  obtain ⟨p, hp⟩ := hne
  have := nhdsNE_neBot p
  refine eq_of_frequently_eq hf hg (p := p) (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hp)] with x hx using hfg hx

end RiemannSurface
