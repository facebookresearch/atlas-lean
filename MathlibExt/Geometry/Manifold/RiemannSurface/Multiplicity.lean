/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import MathlibExt.Analysis.Complex.LocalNormalForm

/-!
# Multiplicity and ramification of holomorphic maps

Let `X` and `Y` be one-dimensional complex manifolds: topological spaces with `ChartedSpace ℂ`
structures whose chart changes are complex differentiable (`IsManifold 𝓘(ℂ) 1`; analytic or smooth
structures provide this instance). For a map `f : X → Y` and `p : X`, the multiplicity
`RiemannSurface.multiplicityAt f p` is the order of vanishing, as a natural number (Mathlib's
`analyticOrderNatAt`), at `chartAt ℂ p p` of `z ↦ F z - F (chartAt ℂ p p)`, where
`F = writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p f` is `f` read in the preferred charts at `p` and `f p`; it is
`0` when `f` is constant near `p`. A ramification point is a point of multiplicity at least `2`
(`RiemannSurface.IsRamificationPoint`).

## Main results

For `f` holomorphic (`MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)`) at every point near `p`:

* `RiemannSurface.multiplicityAt_eq_analyticOrderNatAt` (with the unfolded form
  `RiemannSurface.multiplicityAt_eq_toNat_analyticOrderAt`): the multiplicity can be computed in
  any charts of the maximal atlases around `p` and `f p`.
* `RiemannSurface.one_le_multiplicityAt_iff`: `1 ≤ multiplicityAt f p` if and only if `f` is not
  constant near `p`.
* `RiemannSurface.exists_eq_add_pow_multiplicityAt` (local normal form): if `f` is not constant
  near `p` and `m = multiplicityAt f p`, then `ψ (f x) = ψ (f p) + u (φ x) ^ m` for `x` near `p`,
  where `φ = chartAt ℂ p`, `ψ = chartAt ℂ (f p)` and `u` is an injective analytic function near
  `φ p`, vanishing at `φ p`, with nonzero derivative there.
* `RiemannSurface.multiplicityAt_eq_one_iff` and `RiemannSurface.isRamificationPoint_iff`: the
  multiplicity is `1` exactly when `mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0`, and a point where `f` is not
  locally constant is a ramification point exactly when `mfderiv 𝓘(ℂ) 𝓘(ℂ) f p = 0`.
* `RiemannSurface.eventually_not_isRamificationPoint`: the points near `p` other than `p` are not
  ramification points; so for `f` holomorphic on a compact `X`, the ramification points form a
  finite set (`RiemannSurface.finite_setOf_isRamificationPoint`).

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, AMS, 1995, Chapter II, Proposition 4.1,
  Definition 4.2, the case `m = 1` of Lemma 4.4, Definition 4.5 and the discreteness of
  ramification points noted after it.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold

/-- An open partial homeomorphism `e` sends punctured neighbourhoods of a point `x` of its source to
punctured neighbourhoods of `e x`. -/
theorem OpenPartialHomeomorph.tendsto_nhdsNE {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : OpenPartialHomeomorph α β) {x : α} (hx : x ∈ e.source) :
    Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((e.continuousAt hx).mono_left nhdsWithin_le_nhds) (e.eventually_ne_nhdsWithin hx)

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The multiplicity of `f : X → Y` at `p`, for `X` and `Y` charted on `ℂ`: Mathlib's
`analyticOrderNatAt` (the order of vanishing as a natural number) at `chartAt ℂ p p` of
`z ↦ F z - F (chartAt ℂ p p)`, where `F = writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p f` is `f` read in the
preferred charts at `p` and `f p`. Following that convention it is `0` if `F` is constant near
`chartAt ℂ p p`, and also `0` if `F` is not analytic at `chartAt ℂ p p`. -/
noncomputable def multiplicityAt (f : X → Y) (p : X) : ℕ :=
  analyticOrderNatAt (fun z ↦ writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p f z -
    writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p f (extChartAt 𝓘(ℂ) p p)) (extChartAt 𝓘(ℂ) p p)

/-- `p` is a ramification point of `f : X → Y` if the multiplicity of `f` at `p` is at least
`2`. In particular a map that is constant near `p` has multiplicity `0` at `p`, so `p` is not a
ramification point. -/
def IsRamificationPoint (f : X → Y) (p : X) : Prop :=
  2 ≤ multiplicityAt f p

/-- `f` read in the preferred charts at `p` and `f p`. -/
private lemma writtenInExtChartAt_eq (f : X → Y) (p : X) :
    writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p f = chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm := by
  ext z
  simp [writtenInExtChartAt, mfld_simps]

private lemma multiplicityAt_def (f : X → Y) (p : X) :
    multiplicityAt f p = (analyticOrderAt (fun z ↦ (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) z -
      (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) (chartAt ℂ p p)).toNat := by
  simp only [multiplicityAt, analyticOrderNatAt, writtenInExtChartAt_eq]
  simp [mfld_simps]

variable {f : X → Y} {p : X} {e : OpenPartialHomeomorph X ℂ} {e' : OpenPartialHomeomorph Y ℂ}

/-- An open set around `e p` on which `f` read in the charts `e`, `e'` is defined and analytic. -/
private lemma exists_isOpen_analyticOnNhd (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y) (hp : p ∈ e.source) (hfp : f p ∈ e'.source)
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    ∃ W : Set ℂ, IsOpen W ∧ e p ∈ W ∧ W ⊆ e.target ∧
      (∀ z ∈ W, f (e.symm z) ∈ e'.source ∧ ∀ᶠ y in 𝓝 (e.symm z),
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧ AnalyticOnNhd ℂ (e' ∘ f ∘ e.symm) W := by
  obtain ⟨V, hVf, hVo, hpV⟩ := eventually_nhds_iff.mp hf
  have hfc : ContinuousOn f V := fun x hx ↦ (hVf x hx).continuousAt.continuousWithinAt
  set W := e.target ∩ e.symm ⁻¹' (V ∩ f ⁻¹' e'.source)
  have hWo : IsOpen W := e.isOpen_inter_preimage_symm (hfc.isOpen_inter_preimage hVo e'.open_source)
  have hpW : e p ∈ W := ⟨e.map_source hp, by simp [e.left_inv hp, hpV, hfp]⟩
  refine ⟨W, hWo, hpW, inter_subset_left, fun z hz ↦ ⟨hz.2.2,
    eventually_nhds_iff.mpr ⟨V, hVf, hVo, hz.2.1⟩⟩, DifferentiableOn.analyticOnNhd ?_ hWo⟩
  intro z hz
  have hx : e.symm z ∈ e.source := e.map_target hz.1
  have h := ((mdifferentiableWithinAt_iff_of_mem_maximalAtlas he he' hx hz.2.2).mp
    (mdifferentiableWithinAt_univ.mpr (hVf _ hz.2.1))).2
  simp only [preimage_univ, univ_inter, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, Function.comp_id, Function.id_comp,
    Function.comp_apply, id, e.right_inv hz.1] at h
  exact (h.differentiableAt univ_mem).differentiableWithinAt

/-- **Holomorphic maps are analytic in charts.** Let `X` and `Y` be topological spaces with charts
to `ℂ` (`ChartedSpace ℂ`), and let `f : X → Y` be holomorphic at every point near `p`. For charts
`e` of the maximal atlas of `X` with `p ∈ e.source` and `e'` of the maximal atlas of `Y` with
`f p ∈ e'.source`, `e' ∘ f ∘ e.symm` is analytic at `e p`. -/
theorem analyticAt_comp_comp_symm (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y) (hp : p ∈ e.source) (hfp : f p ∈ e'.source)
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    AnalyticAt ℂ (e' ∘ f ∘ e.symm) (e p) :=
  let ⟨_, _, hpW, _, _, hW⟩ := exists_isOpen_analyticOnNhd he he' hp hfp hf
  hW _ hpW

private lemma chartAt_mem_maximalAtlas {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) 1 Z] (q : Z) : chartAt ℂ q ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Z :=
  IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) q

/-- A change of charts of the maximal atlas is analytic with nonzero derivative. -/
private lemma analyticAt_transition {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) 1 Z] {q : Z} {e₁ e₂ : OpenPartialHomeomorph Z ℂ}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Z) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Z)
    (hq₁ : q ∈ e₁.source) (hq₂ : q ∈ e₂.source) :
    AnalyticAt ℂ (e₂ ∘ e₁.symm) (e₁ q) ∧ deriv (e₂ ∘ e₁.symm) (e₁ q) ≠ 0 := by
  have hid : ∀ᶠ x in 𝓝 q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (id : Z → Z) x :=
    Eventually.of_forall fun _ ↦ mdifferentiableAt_id
  have h12 : AnalyticAt ℂ (e₂ ∘ e₁.symm) (e₁ q) :=
    analyticAt_comp_comp_symm (f := id) he₁ he₂ hq₁ hq₂ hid
  have h21 : AnalyticAt ℂ (e₁ ∘ e₂.symm) (e₂ q) :=
    analyticAt_comp_comp_symm (f := id) he₂ he₁ hq₂ hq₁ hid
  refine ⟨h12, fun h0 ↦ ?_⟩
  have h21' : HasDerivAt (e₁ ∘ e₂.symm) (deriv (e₁ ∘ e₂.symm) (e₂ q))
      ((e₂ ∘ e₁.symm) (e₁ q)) := by
    rw [Function.comp_apply, e₁.left_inv hq₁]
    exact h21.differentiableAt.hasDerivAt
  have hcomp := h21'.comp (e₁ q) h12.differentiableAt.hasDerivAt
  have hid' : HasDerivAt ((e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm)) 1 (e₁ q) := by
    refine (hasDerivAt_id _).congr_of_eventuallyEq ?_
    have hsymm : e₁.symm (e₁ q) = q := e₁.left_inv hq₁
    filter_upwards [e₁.open_target.mem_nhds (e₁.map_source hq₁),
      (e₁.continuousAt_symm (e₁.map_source hq₁)).preimage_mem_nhds
        (e₂.open_source.mem_nhds (by rw [hsymm]; exact hq₂))] with z hz1 hz2
    simp [e₂.left_inv hz2, e₁.right_inv hz1]
  have := hcomp.unique hid'
  rw [h0, mul_zero] at this
  exact zero_ne_one this

variable [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]

/-- The order of vanishing of `f` read in charts of the maximal atlases does not depend on the
charts. -/
private lemma analyticOrderAt_chart_eq {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    {e₁' e₂' : OpenPartialHomeomorph Y ℂ} (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (he₁' : e₁' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y)
    (he₂' : e₂' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y) (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source)
    (hfp₁ : f p ∈ e₁'.source) (hfp₂ : f p ∈ e₂'.source)
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    analyticOrderAt (fun z ↦ (e₁' ∘ f ∘ e₁.symm) z - (e₁' ∘ f ∘ e₁.symm) (e₁ p)) (e₁ p) =
      analyticOrderAt (fun z ↦ (e₂' ∘ f ∘ e₂.symm) z - (e₂' ∘ f ∘ e₂.symm) (e₂ p)) (e₂ p) := by
  set F₂ := e₂' ∘ f ∘ e₂.symm
  set S := e₂ ∘ e₁.symm
  set T := e₁' ∘ e₂'.symm
  obtain ⟨hS, hS'⟩ := analyticAt_transition he₁ he₂ hp₁ hp₂
  obtain ⟨hT, hT'⟩ := analyticAt_transition he₂' he₁' hfp₂ hfp₁
  have hF₂ : AnalyticAt ℂ F₂ (e₂ p) := analyticAt_comp_comp_symm he₂ he₂' hp₂ hfp₂ hf
  have hSp : S (e₁ p) = e₂ p := by simp [S, e₁.left_inv hp₁]
  have hFS : AnalyticAt ℂ (F₂ ∘ S) (e₁ p) := by
    refine AnalyticAt.comp ?_ hS
    rwa [hSp]
  have hw₀ : (F₂ ∘ S) (e₁ p) = e₂' (f p) := by simp [F₂, S, e₁.left_inv hp₁, e₂.left_inv hp₂]
  -- near `e₁ p`, `f` read in `e₁`, `e₁'` is `T ∘ F₂ ∘ S`
  have hev : (fun z ↦ (e₁' ∘ f ∘ e₁.symm) z - (e₁' ∘ f ∘ e₁.symm) (e₁ p)) =ᶠ[𝓝 (e₁ p)]
      (fun w ↦ T w - T (e₂' (f p))) ∘ (F₂ ∘ S) := by
    have hsymm : e₁.symm (e₁ p) = p := e₁.left_inv hp₁
    have hfc : ContinuousAt f p := hf.self_of_nhds.continuousAt
    filter_upwards [e₁.open_target.mem_nhds (e₁.map_source hp₁),
      (e₁.continuousAt_symm (e₁.map_source hp₁)).preimage_mem_nhds
        (hsymm ▸ inter_mem (e₂.open_source.mem_nhds hp₂)
          (hfc.preimage_mem_nhds (e₂'.open_source.mem_nhds hfp₂)))] with z hz1 hz2
    simp [F₂, S, T, e₂.left_inv hz2.1, e₂'.left_inv hz2.2, e₂'.left_inv hfp₂, hsymm]
  rw [analyticOrderAt_congr hev]
  have hTa : AnalyticAt ℂ (fun w ↦ T w - T (e₂' (f p))) ((F₂ ∘ S) (e₁ p)) := by
    rw [hw₀]
    exact hT.sub analyticAt_const
  rw [hTa.analyticOrderAt_comp hFS, hw₀, hT.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hT',
    one_mul]
  have hF₂p : F₂ (e₂ p) = e₂' (f p) := by simp [F₂, e₂.left_inv hp₂]
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := fun z ↦ F₂ z - F₂ (e₂ p)) hS hS'
  simp only [Function.comp_apply, e₁.left_inv hp₁] at h
  rw [← h, hF₂p]
  rfl

/-- **Chart independence of the multiplicity.** Let `X` and `Y` be one-dimensional complex manifolds
(`ChartedSpace ℂ` with `IsManifold 𝓘(ℂ) 1`), and let `f : X → Y` be holomorphic at every point near
`p`. For any charts `e` of the maximal atlas of `X` with `p ∈ e.source` and `e'` of the maximal
atlas of `Y` with `f p ∈ e'.source`, `multiplicityAt f p` is `analyticOrderNatAt` at `e p` of
`z ↦ G z - G (e p)`, where `G = e' ∘ f ∘ e.symm`. In particular, when `f` is constant near `p` the
order is `⊤` and the multiplicity is `0`. -/
theorem multiplicityAt_eq_analyticOrderNatAt (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y) (hp : p ∈ e.source) (hfp : f p ∈ e'.source)
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    multiplicityAt f p =
      analyticOrderNatAt (fun z ↦ (e' ∘ f ∘ e.symm) z - (e' ∘ f ∘ e.symm) (e p)) (e p) := by
  unfold analyticOrderNatAt
  rw [multiplicityAt_def, analyticOrderAt_chart_eq he (chartAt_mem_maximalAtlas p) he'
    (chartAt_mem_maximalAtlas (f p)) hp (mem_chart_source ℂ p) hfp (mem_chart_source ℂ (f p)) hf]

/-- Let `X` and `Y` be one-dimensional complex manifolds (`ChartedSpace ℂ` with
`IsManifold 𝓘(ℂ) 1`), and let `f : X → Y` be holomorphic at every point near `p`. For any charts `e`
of the maximal atlas of `X` with `p ∈ e.source` and `e'` of the maximal atlas of `Y` with
`f p ∈ e'.source`, `multiplicityAt f p` is `(analyticOrderAt (fun z ↦ G z - G (e p)) (e p)).toNat`,
where `G = e' ∘ f ∘ e.symm`: `multiplicityAt_eq_analyticOrderNatAt` with `analyticOrderNatAt`
unfolded. -/
theorem multiplicityAt_eq_toNat_analyticOrderAt (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y) (hp : p ∈ e.source) (hfp : f p ∈ e'.source)
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    multiplicityAt f p =
      (analyticOrderAt (fun z ↦ (e' ∘ f ∘ e.symm) z - (e' ∘ f ∘ e.symm) (e p)) (e p)).toNat :=
  multiplicityAt_eq_analyticOrderNatAt he he' hp hfp hf

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
/-- The preferred chart at `p` sends punctured neighbourhoods of `p` to punctured neighbourhoods of
`chartAt ℂ p p`: `OpenPartialHomeomorph.tendsto_nhdsNE` for the chart. -/
theorem tendsto_chartAt_nhdsNE (p : X) :
    Tendsto (chartAt ℂ p) (𝓝[≠] p) (𝓝[≠] (chartAt ℂ p p)) :=
  (chartAt ℂ p).tendsto_nhdsNE (mem_chart_source ℂ p)

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
/-- Near `chartAt ℂ p p`, `f` read in the preferred charts is constant exactly when `f` is constant
near `p`. -/
private lemma eventually_chart_eq_iff (hfc : ContinuousAt f p) :
    (∀ᶠ z in 𝓝 (chartAt ℂ p p), (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) z -
      (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = 0) ↔
      ∀ᶠ x in 𝓝 p, f x = f p := by
  have hp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hfp : f p ∈ (chartAt ℂ (f p)).source := mem_chart_source ℂ (f p)
  have hsymm : (chartAt ℂ p).symm (chartAt ℂ p p) = p := (chartAt ℂ p).left_inv hp
  simp only [Function.comp_apply, hsymm, sub_eq_zero]
  constructor
  · intro h
    have h' := ((chartAt ℂ p).continuousAt hp).eventually h
    filter_upwards [h', (chartAt ℂ p).open_source.mem_nhds hp,
      hfc.preimage_mem_nhds ((chartAt ℂ (f p)).open_source.mem_nhds hfp)] with x hx hxs hxf
    rw [(chartAt ℂ p).left_inv hxs] at hx
    exact (chartAt ℂ (f p)).injOn hxf hfp hx
  · intro h
    have h' := ((chartAt ℂ p).continuousAt_symm ((chartAt ℂ p).map_source hp)).eventually
      (by rw [hsymm]; exact h)
    filter_upwards [h'] with z hz
    rw [hz]

private lemma analyticOrderAt_chart_ne_zero (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    analyticOrderAt (fun z ↦ (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) z -
      (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) (chartAt ℂ p p) ≠ 0 := by
  have hF := analyticAt_comp_comp_symm (chartAt_mem_maximalAtlas p)
    (chartAt_mem_maximalAtlas (f p)) (mem_chart_source ℂ p)
    (mem_chart_source ℂ (f p)) hf
  have hFs : AnalyticAt ℂ (fun z ↦ (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) z -
      (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) (chartAt ℂ p p) :=
    hF.sub analyticAt_const
  exact hFs.analyticOrderAt_ne_zero.mpr (sub_self _)

private lemma one_le_toNat_iff {r : ℕ∞} (h : r ≠ 0) : 1 ≤ r.toNat ↔ r ≠ ⊤ := by
  induction r using ENat.recTopCoe with
  | top => simp
  | coe k =>
    have : k ≠ 0 := by exact_mod_cast h
    simp only [ENat.toNat_natCast, ne_eq, ENat.natCast_ne_top, not_false_eq_true, iff_true]
    omega

/-- **Positivity of the multiplicity.** Let `X` and `Y` be one-dimensional complex manifolds
(`ChartedSpace ℂ` with `IsManifold 𝓘(ℂ) 1`), and let `f : X → Y` be holomorphic at every point
near `p`. Then `1 ≤ multiplicityAt f p` if and only if `f` is not constant on any neighbourhood of
`p`. -/
theorem one_le_multiplicityAt_iff (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    1 ≤ multiplicityAt f p ↔ ¬ ∀ᶠ x in 𝓝 p, f x = f p := by
  rw [multiplicityAt_def, ← eventually_chart_eq_iff hf.self_of_nhds.continuousAt,
    ← analyticOrderAt_eq_top]
  exact one_le_toNat_iff (analyticOrderAt_chart_ne_zero hf)

/-- **Local normal form.** Let `X` and `Y` be one-dimensional complex manifolds (`ChartedSpace ℂ`
with `IsManifold 𝓘(ℂ) 1`), and let `f : X → Y` be holomorphic at every point near `p` and not
constant on any neighbourhood of `p`, and let `m = multiplicityAt f p`, `φ = chartAt ℂ p`,
`ψ = chartAt ℂ (f p)`. There are an open set `s ∋ φ p` and a function `u : ℂ → ℂ`, analytic at every
point of `s` and injective on `s`, with `u (φ p) = 0` and `deriv u (φ p) ≠ 0`, such that every
`x ∈ φ.source` with `φ x ∈ s` satisfies `f x ∈ ψ.source` and `ψ (f x) = ψ (f p) + u (φ x) ^ m`: in
the coordinate `u ∘ φ` near `p` and the coordinate `ψ - ψ (f p)` near `f p`, `f` is `ζ ↦ ζ ^ m`. -/
theorem exists_eq_add_pow_multiplicityAt (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hnc : ¬ ∀ᶠ x in 𝓝 p, f x = f p) :
    ∃ u : ℂ → ℂ, ∃ s : Set ℂ, IsOpen s ∧ chartAt ℂ p p ∈ s ∧ u (chartAt ℂ p p) = 0 ∧
      deriv u (chartAt ℂ p p) ≠ 0 ∧ (∀ z ∈ s, AnalyticAt ℂ u z) ∧ InjOn u s ∧
        ∀ x ∈ (chartAt ℂ p).source, chartAt ℂ p x ∈ s → f x ∈ (chartAt ℂ (f p)).source ∧
          chartAt ℂ (f p) (f x) =
            chartAt ℂ (f p) (f p) + u (chartAt ℂ p x) ^ multiplicityAt f p := by
  set φ := chartAt ℂ p
  set ψ := chartAt ℂ (f p)
  have hp : p ∈ φ.source := mem_chart_source ℂ p
  obtain ⟨W, hWo, hpW, hWt, hWf, hWa⟩ := exists_isOpen_analyticOnNhd (chartAt_mem_maximalAtlas p)
    (chartAt_mem_maximalAtlas (f p)) hp (mem_chart_source ℂ (f p)) hf
  have hord : analyticOrderAt (fun z ↦ (ψ ∘ f ∘ φ.symm) z - (ψ ∘ f ∘ φ.symm) (φ p)) (φ p) =
      (multiplicityAt f p : ℕ∞) := by
    have htop :
        analyticOrderAt (fun z ↦ (ψ ∘ f ∘ φ.symm) z - (ψ ∘ f ∘ φ.symm) (φ p)) (φ p) ≠ ⊤ := by
      rw [ne_eq, analyticOrderAt_eq_top, eventually_chart_eq_iff hf.self_of_nhds.continuousAt]
      exact hnc
    rw [multiplicityAt_def, ENat.natCast_toNat htop]
  obtain ⟨u, s₀, hs₀, hps₀, hu0, hd, ha, hinj, hnf⟩ :=
    (hWa _ hpW).exists_eq_add_pow_of_analyticOrderAt_eq hord
  refine ⟨u, s₀ ∩ W, hs₀.inter hWo, ⟨hps₀, hpW⟩, hu0, hd, fun z hz ↦ ha z hz.1,
    hinj.mono inter_subset_left, fun x hx hxs ↦ ?_⟩
  have hxx : φ.symm (φ x) = x := φ.left_inv hx
  have hfx := (hWf _ hxs.2).1
  rw [hxx] at hfx
  refine ⟨hfx, ?_⟩
  have h := hnf _ hxs.1
  simp only [Function.comp_apply] at h
  rw [show (chartAt ℂ p).symm (φ x) = x from hxx,
    show (chartAt ℂ p).symm (chartAt ℂ p p) = p from φ.left_inv hp] at h
  exact h

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
/-- `mfderiv` vanishes exactly when the derivative of `f` read in the preferred charts does. -/
private lemma mfderiv_eq_zero_iff (hfp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) f p = 0 ↔
      deriv (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = 0 := by
  have h1 : ∀ v : ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) f p v =
      v * deriv (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
    intro v
    rw [hfp.mfderiv, writtenInExtChartAt_eq]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_coe,
      Function.id_comp]
    change fderiv ℂ (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) v = _
    calc fderiv ℂ (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) v
        = fderiv ℂ (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) (v • 1) := by
          rw [smul_eq_mul, mul_one]
      _ = _ := by rw [ContinuousLinearMap.map_smul, smul_eq_mul]; rfl
  constructor
  · intro h0
    have := h1 1
    rw [h0, one_mul] at this
    exact this.symm
  · intro h0
    ext
    exact (h1 1).trans (by rw [h0, mul_zero]; rfl)

/-- **Multiplicity one.** Let `X` and `Y` be one-dimensional complex manifolds (`ChartedSpace ℂ`
with `IsManifold 𝓘(ℂ) 1`), and let `f : X → Y` be holomorphic at every point near `p`. Then
`multiplicityAt f p = 1` if and only if `mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0`. -/
theorem multiplicityAt_eq_one_iff (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    multiplicityAt f p = 1 ↔ mfderiv 𝓘(ℂ) 𝓘(ℂ) f p ≠ 0 := by
  have hF := analyticAt_comp_comp_symm (chartAt_mem_maximalAtlas p) (chartAt_mem_maximalAtlas (f p))
    (mem_chart_source ℂ p) (mem_chart_source ℂ (f p)) hf
  rw [ne_eq, mfderiv_eq_zero_iff hf.self_of_nhds, multiplicityAt_def]
  constructor
  · intro h h0
    have hord := hF.analyticOrderAt_deriv_add_one
    rw [(ENat.toNat_eq_iff one_ne_zero).mp h] at hord
    have hd0 : analyticOrderAt (deriv (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm))
        (chartAt ℂ p p) ≠ 0 :=
      (hF.deriv : AnalyticAt ℂ (deriv (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm))
        (chartAt ℂ p p)).analyticOrderAt_ne_zero.mpr h0
    exact hd0 (by simpa using hord)
  · intro h0
    rw [hF.analyticOrderAt_sub_eq_one_of_deriv_ne_zero h0]
    rfl

/-- **Ramification points.** Let `X` and `Y` be one-dimensional complex manifolds (`ChartedSpace ℂ`
with `IsManifold 𝓘(ℂ) 1`), and let `f : X → Y` be holomorphic at every point near `p` and not
constant on any neighbourhood of `p`. Then `p` is a ramification point of `f` if and only if
`mfderiv 𝓘(ℂ) 𝓘(ℂ) f p = 0`. -/
theorem isRamificationPoint_iff (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hnc : ¬ ∀ᶠ x in 𝓝 p, f x = f p) :
    IsRamificationPoint f p ↔ mfderiv 𝓘(ℂ) 𝓘(ℂ) f p = 0 := by
  have h1 := (one_le_multiplicityAt_iff hf).mpr hnc
  have h2 := multiplicityAt_eq_one_iff hf
  rw [IsRamificationPoint]
  constructor
  · intro h
    by_contra hne
    have := h2.mpr hne
    omega
  · intro h
    have : multiplicityAt f p ≠ 1 := fun h' ↦ h2.mp h' h
    omega

/-- Ramification points are isolated, near a point where `f` is not locally constant. -/
private lemma eventually_not_isRamificationPoint_of_not_eventually_eq
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) (hnc : ¬ ∀ᶠ x in 𝓝 p, f x = f p) :
    ∀ᶠ x in 𝓝[≠] p, ¬ IsRamificationPoint f x := by
  set φ := chartAt ℂ p
  set ψ := chartAt ℂ (f p)
  have hp : p ∈ φ.source := mem_chart_source ℂ p
  have hfp : f p ∈ ψ.source := mem_chart_source ℂ (f p)
  have hfc : ContinuousAt f p := hf.self_of_nhds.continuousAt
  obtain ⟨W, hWo, hpW, hWt, hWf, hWa⟩ := exists_isOpen_analyticOnNhd (chartAt_mem_maximalAtlas p)
    (chartAt_mem_maximalAtlas (f p)) hp hfp hf
  set F := ψ ∘ f ∘ φ.symm
  -- the derivative of `F` does not vanish near `φ p`, except possibly at `φ p`
  have hder : ∀ᶠ z in 𝓝[≠] (φ p), deriv F z ≠ 0 := by
    refine ((hWa _ hpW).deriv.eventually_eq_zero_or_eventually_ne_zero).resolve_left fun h ↦ hnc ?_
    rw [← eventually_chart_eq_iff hfc, ← analyticOrderAt_eq_top,
      ← (hWa _ hpW).analyticOrderAt_deriv_add_one,
      analyticOrderAt_eq_top.mpr h, top_add]
  filter_upwards [(tendsto_chartAt_nhdsNE p).eventually hder,
    nhdsWithin_le_nhds (φ.open_source.mem_nhds hp),
    nhdsWithin_le_nhds ((φ.continuousAt hp).preimage_mem_nhds (hWo.mem_nhds hpW)),
    nhdsWithin_le_nhds (hfc.preimage_mem_nhds (ψ.open_source.mem_nhds hfp)),
    nhdsWithin_le_nhds hf.eventually_nhds] with x hx hxs hxW hfx hfx'
  have hFx : AnalyticAt ℂ F (φ x) := hWa _ hxW
  rw [IsRamificationPoint, multiplicityAt_eq_toNat_analyticOrderAt (chartAt_mem_maximalAtlas p)
    (chartAt_mem_maximalAtlas (f p)) hxs hfx hfx',
    hFx.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hx]
  simp

/-- **Ramification points are isolated.** Let `X` and `Y` be one-dimensional complex manifolds
(`ChartedSpace ℂ` with `IsManifold 𝓘(ℂ) 1`), and let `f : X → Y` be holomorphic at every point near
`p`. Then no point near `p` other than `p` is a ramification point of `f`. -/
theorem eventually_not_isRamificationPoint
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    ∀ᶠ x in 𝓝[≠] p, ¬ IsRamificationPoint f x := by
  by_cases hnc : ∀ᶠ x in 𝓝 p, f x = f p
  · -- `f` is constant near `p`, so its multiplicity vanishes near `p`
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hf.eventually_nhds, hnc.eventually_nhds, hnc] with x hfx hcx hx
    have hcx' : ∀ᶠ y in 𝓝 x, f y = f x := by
      filter_upwards [hcx] with y hy
      rw [hy, hx]
    have h := (one_le_multiplicityAt_iff hfx).not.mpr (not_not.mpr hcx')
    rw [IsRamificationPoint]
    omega
  · exact eventually_not_isRamificationPoint_of_not_eventually_eq hf hnc

/-- **Finiteness of the ramification set.** Let `X` and `Y` be one-dimensional complex manifolds
(`ChartedSpace ℂ` with `IsManifold 𝓘(ℂ) 1`), `X` compact, and let `f : X → Y` be holomorphic. Then
`f` has finitely many ramification points. -/
theorem finite_setOf_isRamificationPoint [CompactSpace X]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) : {p | IsRamificationPoint f p}.Finite := by
  have hU : ∀ p : X, {x | x ≠ p → ¬ IsRamificationPoint f x} ∈ 𝓝 p := fun p ↦
    eventually_nhdsWithin_iff.mp (eventually_not_isRamificationPoint (Eventually.of_forall hf))
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun p _ ↦ hU p
  refine t.finite_toSet.subset fun x hx ↦ ?_
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  by_contra hxt
  exact hxq (fun h ↦ hxt (h ▸ hq)) hx

end RiemannSurface
