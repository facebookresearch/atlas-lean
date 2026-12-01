/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The inverse function theorem on manifolds

This file proves the inverse function theorem for maps between manifolds without boundary over
`ℝ` or `ℂ`: a map which is `C^n` (with `n ≥ 1`, possibly `∞` or `ω`) on a neighbourhood of a point
and whose manifold derivative at that point is a continuous linear isomorphism is a `C^n` local
diffeomorphism there. In this form the source may be modelled on any Banach space and the target
on any normed space. Together with Mathlib's converse (`IsLocalDiffeomorphAt.isInvertible_mfderiv`)
this characterises local diffeomorphisms by their derivatives.

## Main results

* `HasFDerivAt.isLocalDiffeomorphAt`: the inverse function theorem between normed spaces, stated
  with Mathlib's `IsLocalDiffeomorphAt`.
* `IsLocalDiffeomorphAt.congr_of_eventuallyEq`: being a local diffeomorphism at a point only
  depends on the germ of the map at that point.
* `IsLocalDiffeomorphAt.eventually_contMDiffAt`: a `C^n` local diffeomorphism at a point is `C^n`
  on a neighbourhood of that point.
* `IsLocalDiffeomorphAt.of_isInvertible_mfderiv`: the inverse function theorem on manifolds
  without boundary, the source modelled on a Banach space.
* `IsLocalDiffeomorphAt.of_contMDiffAt_of_isInvertible_mfderiv`: the same for `n ≠ ∞`, assuming
  only that the map is `C^n` at the point.
* `IsLocalDiffeomorphAt.of_bijective_mfderiv`: the same with a bijective derivative, both models
  being Banach spaces.
* `isLocalDiffeomorphAt_iff_eventually_contMDiffAt_and_isInvertible_mfderiv`: a map is a local
  diffeomorphism at a point if and only if it is `C^n` near the point and its derivative there is
  invertible.
* `isLocalDiffeomorph_iff_contMDiff_and_bijective_mfderiv`: a map is a local diffeomorphism if
  and only if it is `C^n` and its derivative is injective and surjective at every point; its
  corollary `isLocalDiffeomorph_iff_bijective_mfderiv` assumes the map `C^n`.
* `IsLocalDiffeomorphAt.of_injective_mfderiv`, `IsLocalDiffeomorphAt.of_surjective_mfderiv`,
  `IsLocalDiffeomorph.of_injective_mfderiv`, `IsLocalDiffeomorph.of_surjective_mfderiv`: between
  manifolds of the same finite dimension, injectivity or surjectivity of the derivative suffices,
  at a point or at every point.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 4.5 and Proposition 4.8.
  The results here give Theorem 4.5 without the connectedness of the neighbourhoods and under
  weaker hypotheses (`C^n` near the point with `n ≥ 1`, Banach models, `ℝ` or `ℂ`), and
  Proposition 4.8 with immersions and submersions read in Lee's sense, as maps whose differential
  is injective, respectively surjective, at every point, not as Mathlib's normal-form
  `Manifold.IsImmersion` and `Manifold.IsSubmersion`. In finite dimensions, ATLAS shows that
  Lee's notions imply Mathlib's at each point, by
  `MathlibExt.Geometry.Manifold.ImmersionOfInjectiveMFDerivWanted.immersionAt_of_injective_mfderiv`
  and `Manifold.IsSubmersionAt.of_surjective_mfderiv`; for immersions the converse is Mathlib's
  `Manifold.IsImmersionAt.mfderiv_injective`.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter
open scoped Topology Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

/-- A map which restricts to a bijection between open sets, `C^n` with a `C^n` inverse, is a local
diffeomorphism at every point of its domain. -/
private theorem isLocalDiffeomorphAt_of_invOn {f : M → N} {g : N → M} {U : Set M} {V : Set N}
    (hU : IsOpen U) (hV : IsOpen V) (hfUV : MapsTo f U V) (hgVU : MapsTo g V U)
    (hinv : InvOn g f U V) (hf : ContMDiffOn I J n f U) (hg : ContMDiffOn J I n g V)
    {x : M} (hx : x ∈ U) : IsLocalDiffeomorphAt I J n f x :=
  PartialDiffeomorph.isLocalDiffeomorphAt I J n
    { toFun := f
      invFun := g
      source := U
      target := V
      map_source' := hfUV
      map_target' := hgVU
      left_inv' := hinv.1
      right_inv' := hinv.2
      open_source := hU
      open_target := hV
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := hg } hx

/-- A local diffeomorphism at `x` agrees, on the target of its chosen local inverse, with the
inverse of that local inverse. -/
private theorem IsLocalDiffeomorphAt.eqOn_localInverse_symm {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) :
    EqOn f hf.localInverse.symm hf.localInverse.target := by
  intro y hy
  exact (congrArg f (hf.localInverse.right_inv hy)).symm.trans
    (hf.localInverse_right_inv (hf.localInverse.map_target hy))

/-- A local diffeomorphism at `x` is `C^n` on the target of its chosen local inverse. -/
private theorem IsLocalDiffeomorphAt.contMDiffOn_localInverse_target {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) :
    ContMDiffOn I J n f hf.localInverse.target :=
  hf.localInverse.symm.contMDiffOn.congr hf.eqOn_localInverse_symm

/-- **Local diffeomorphisms only depend on germs.** If `f : M → N` is a `C^n` local
diffeomorphism at `x` and `g : M → N` agrees with `f` on a neighbourhood of `x`, then `g` is a
`C^n` local diffeomorphism at `x`. -/
theorem IsLocalDiffeomorphAt.congr_of_eventuallyEq {f g : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) (h : g =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt I J n g x := by
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.mp h
  let Ψ := hf.localInverse
  have hfsrc : ∀ y ∈ Ψ.target, f y ∈ Ψ.source := fun y hy ↦ by
    rw [hf.eqOn_localInverse_symm hy]
    exact hf.localInverse.map_target hy
  refine isLocalDiffeomorphAt_of_invOn (g := Ψ) (U := Ψ.target ∩ W)
    (V := Ψ.source ∩ Ψ ⁻¹' W) (Ψ.open_target.inter hWo)
    (Ψ.contMDiffOn.continuousOn.isOpen_inter_preimage Ψ.open_source hWo) ?_ ?_ ⟨?_, ?_⟩
    ((hf.contMDiffOn_localInverse_target.mono inter_subset_left).congr fun y hy ↦ hW y hy.2)
    (Ψ.contMDiffOn.mono inter_subset_left) ⟨hf.localInverse_mem_target, hxW⟩
  · intro y hy
    rw [hW y hy.2]
    refine ⟨hfsrc y hy.1, ?_⟩
    change Ψ (f y) ∈ W
    rw [hf.localInverse_left_inv hy.1]
    exact hy.2
  · intro z hz
    exact ⟨Ψ.map_source hz.1, hz.2⟩
  · intro y hy
    rw [hW y hy.2]
    exact hf.localInverse_left_inv hy.1
  · intro z hz
    rw [hW _ hz.2]
    exact hf.localInverse_right_inv hz.1

/-- An extended chart of a manifold without boundary is a local diffeomorphism at every point of
its source. -/
private theorem isLocalDiffeomorphAt_extChartAt [I.Boundaryless] [IsManifold I n M] {x y : M}
    (hy : y ∈ (chartAt H x).source) :
    IsLocalDiffeomorphAt I 𝓘(𝕜, E) n (extChartAt I x) y := by
  refine isLocalDiffeomorphAt_of_invOn (g := (extChartAt I x).symm) (chartAt H x).open_source
    (isOpen_extChartAt_target x) ?_ ?_ ⟨?_, ?_⟩ contMDiffOn_extChartAt
    (contMDiffOn_extChartAt_symm x) hy
  · intro z hz
    exact (extChartAt I x).map_source (by rwa [extChartAt_source])
  · intro z hz
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x).map_target hz
  · intro z hz
    exact (extChartAt I x).left_inv (by rwa [extChartAt_source])
  · intro z hz
    exact (extChartAt I x).right_inv hz

/-- The inverse of an extended chart of a manifold without boundary is a local diffeomorphism at
every point of its target. -/
private theorem isLocalDiffeomorphAt_extChartAt_symm [I.Boundaryless] [IsManifold I n M] {x : M}
    {z : E} (hz : z ∈ (extChartAt I x).target) :
    IsLocalDiffeomorphAt 𝓘(𝕜, E) I n (extChartAt I x).symm z := by
  refine isLocalDiffeomorphAt_of_invOn (g := extChartAt I x) (isOpen_extChartAt_target x)
    (chartAt H x).open_source ?_ ?_ ⟨?_, ?_⟩ (contMDiffOn_extChartAt_symm x)
    contMDiffOn_extChartAt hz
  · intro w hw
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x).map_target hw
  · intro y hy
    exact (extChartAt I x).map_source (by rwa [extChartAt_source])
  · intro w hw
    exact (extChartAt I x).right_inv hw
  · intro y hy
    exact (extChartAt I x).left_inv (by rwa [extChartAt_source])

/-- If `f` is `C^n` near `x`, its expression in the extended charts at `x` and `f x` is `C^n`
near the image of `x`, when the source manifold has no boundary. -/
private theorem eventually_contDiffAt_writtenInExtChartAt [I.Boundaryless] [IsManifold I n M]
    [IsManifold J n N] {f : M → N} {x : M} (hfn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) :
    ∀ᶠ z in 𝓝 (extChartAt I x x), ContDiffAt 𝕜 n (writtenInExtChartAt I J x f) z := by
  have hfx : ContinuousAt f x := hfn.self_of_nhds.continuousAt
  have hgood : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y ∧ y ∈ (chartAt H x).source ∧
      f y ∈ (chartAt G (f x)).source := by
    filter_upwards [hfn, chart_source_mem_nhds H x,
      hfx.preimage_mem_nhds (chart_source_mem_nhds G (f x))] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hgood' := (continuousAt_extChartAt_symm (I := I) x).preimage_mem_nhds
    (by rwa [extChartAt_to_inv])
  filter_upwards [extChartAt_target_mem_nhds (I := I) x, hgood'] with z hz hzgood
  obtain ⟨hfz, hzsrc, hfzsrc⟩ := hzgood
  rw [← contMDiffAt_iff_contDiffAt]
  exact (contMDiffAt_extChartAt' hfzsrc).comp z (hfz.comp z
    ((contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hz)))

/-- **Inverse function theorem as a statement about local diffeomorphisms of normed spaces.** Let
`𝕜` be `ℝ` or `ℂ`, let `E` be a Banach space and `F` a normed space over `𝕜`, and let
`n ∈ ℕ ∪ {∞, ω}` with `n ≥ 1`. If `f : E → F` is `C^n` at every point of a neighbourhood of `a`
and its derivative at `a` is a continuous linear isomorphism `f' : E ≃L[𝕜] F`, then `f` is a
`C^n` local diffeomorphism at `a`: it restricts to a `C^n` diffeomorphism between an open
neighbourhood of `a` and an open neighbourhood of `f a`. -/
theorem HasFDerivAt.isLocalDiffeomorphAt [IsRCLikeNormedField 𝕜] [CompleteSpace E]
    {f : E → F} {f' : E ≃L[𝕜] F} {a : E} (hn : 1 ≤ n) (hfn : ∀ᶠ z in 𝓝 a, ContDiffAt 𝕜 n f z)
    (hf' : HasFDerivAt f (f' : E →L[𝕜] F) a) :
    IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, F) n f a := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  have hfa : ContDiffAt 𝕜 n f a := hfn.self_of_nhds
  let e := hfa.toOpenPartialHomeomorph f hf' hn0
  have he : (e : E → F) = f := hfa.toOpenPartialHomeomorph_coe hf' hn0
  have hae : a ∈ e.source := hfa.mem_toOpenPartialHomeomorph_source hf' hn0
  have hinv : ∀ᶠ z in 𝓝 a, (fderiv 𝕜 f z).IsInvertible := by
    have ha : (fderiv 𝕜 f a).IsInvertible := by
      rw [hf'.fderiv]
      exact ContinuousLinearMap.isInvertible_equiv
    exact hfa.continuousAt_fderiv hn0 ha.eventually_nhds
  obtain ⟨W, hW, hWo, haW⟩ := eventually_nhds_iff.mp (hfn.and hinv)
  refine isLocalDiffeomorphAt_of_invOn (g := e.symm) (U := e.source ∩ W)
    (V := e.target ∩ e.symm ⁻¹' W) (e.open_source.inter hWo) (e.isOpen_inter_preimage_symm hWo)
    ?_ ?_ ⟨?_, ?_⟩ ?_ ?_ ⟨hae, haW⟩
  · intro z hz
    rw [← he]
    exact ⟨e.map_source hz.1, by simpa [e.left_inv hz.1] using hz.2⟩
  · intro y hy
    exact ⟨e.map_target hy.1, hy.2⟩
  · intro z hz
    rw [← he]
    exact e.left_inv hz.1
  · intro y hy
    rw [← he]
    exact e.right_inv hy.1
  · intro z hz
    exact (hW z hz.2).1.contMDiffAt.contMDiffWithinAt
  · intro y hy
    have hz := hW (e.symm y) hy.2
    obtain ⟨g', hg'⟩ := hz.2
    have hderiv : HasFDerivAt e (g' : E →L[𝕜] F) (e.symm y) := by
      rw [he, hg']
      exact (hz.1.differentiableAt hn0).hasFDerivAt
    exact (e.contDiffAt_symm hy.1 hderiv (he ▸ hz.1)).contMDiffAt.contMDiffWithinAt

/-- **Inverse function theorem on manifolds.** Let `𝕜` be `ℝ` or `ℂ` and let
`n ∈ ℕ ∪ {∞, ω}` with `n ≥ 1`. Let `M` and `N` be `C^n` manifolds without boundary over `𝕜`,
`M` modelled on a Banach space. If `f : M → N` is `C^n` at every point of a neighbourhood of
`x ∈ M` and its manifold derivative at `x` is invertible (a continuous linear isomorphism of the
tangent spaces), then `f` is a `C^n` local diffeomorphism at `x`: it restricts to a `C^n`
diffeomorphism between an open neighbourhood of `x` and an open neighbourhood of `f x`. -/
theorem IsLocalDiffeomorphAt.of_isInvertible_mfderiv [IsRCLikeNormedField 𝕜] [CompleteSpace E]
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hn : 1 ≤ n) (hfn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hf' : (mfderiv I J f x).IsInvertible) :
    IsLocalDiffeomorphAt I J n f x := by
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  obtain ⟨A, hA⟩ := hf'
  let A' : E ≃L[𝕜] F :=
    ((tangentSpaceCastModel I x).symm.trans A).trans (tangentSpaceCastModel J (f x))
  let g := writtenInExtChartAt I J x f
  have hg' : HasFDerivAt g (A' : E →L[𝕜] F) (extChartAt I x x) := by
    have h := (hfn.self_of_nhds.mdifferentiableAt hn0).hasMFDerivAt.2
    rw [I.range_eq_univ, hasFDerivWithinAt_univ, ← hA] at h
    exact h
  have hgx : g (extChartAt I x x) = extChartAt J (f x) (f x) := by
    simp only [g, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hcomp := IsLocalDiffeomorphAt.comp (K := J) (P := N)
    (IsLocalDiffeomorphAt.comp (K := 𝓘(𝕜, F)) (P := F)
      (isLocalDiffeomorphAt_extChartAt (n := n) (mem_chart_source H x))
      (hg'.isLocalDiffeomorphAt hn (eventually_contDiffAt_writtenInExtChartAt hfn)))
    (isLocalDiffeomorphAt_extChartAt_symm (n := n) (hgx ▸ mem_extChartAt_target (f x)))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [chart_source_mem_nhds H x,
    hfn.self_of_nhds.continuousAt.preimage_mem_nhds (chart_source_mem_nhds G (f x))]
    with y hy hfy
  simp only [writtenInExtChartAt, Function.comp_apply]
  rw [(extChartAt I x).left_inv (by rwa [extChartAt_source]),
    (extChartAt J (f x)).left_inv (by rwa [extChartAt_source])]

/-- **Inverse function theorem on manifolds, pointwise smoothness.** Let `𝕜` be `ℝ` or `ℂ` and
let `n ∈ ℕ ∪ {ω}` with `n ≥ 1` (that is, `n ≠ ∞`). Let `M` and `N` be `C^n` manifolds without
boundary over `𝕜`, `M` modelled on a Banach space. If `f : M → N` is `C^n` at `x ∈ M` and its
manifold derivative at `x` is invertible, then `f` is a `C^n` local diffeomorphism at `x`. -/
theorem IsLocalDiffeomorphAt.of_contMDiffAt_of_isInvertible_mfderiv [IsRCLikeNormedField 𝕜]
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hn : 1 ≤ n) (hn' : n ≠ ∞) (hf : ContMDiffAt I J n f x)
    (hf' : (mfderiv I J f x).IsInvertible) :
    IsLocalDiffeomorphAt I J n f x :=
  of_isInvertible_mfderiv hn ((contMDiffAt_iff_contMDiffAt_nhds hn').mp hf) hf'

/-- **Inverse function theorem on Banach manifolds, bijective form.** Let `𝕜` be `ℝ` or `ℂ` and
let `n ∈ ℕ ∪ {∞, ω}` with `n ≥ 1`. Let `M` and `N` be `C^n` manifolds without boundary over `𝕜`
modelled on Banach spaces. If `f : M → N` is `C^n` at every point of a neighbourhood of `x ∈ M`
and its manifold derivative at `x` is bijective, then `f` is a `C^n` local diffeomorphism at
`x`. -/
theorem IsLocalDiffeomorphAt.of_bijective_mfderiv [IsRCLikeNormedField 𝕜] [CompleteSpace E]
    [CompleteSpace F] [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hn : 1 ≤ n) (hfn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hf' : Function.Bijective (mfderiv I J f x)) :
    IsLocalDiffeomorphAt I J n f x := by
  let A : E →L[𝕜] F := mfderiv I J f x
  have hA : A.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hf'.1)
      (LinearMap.range_eq_top.mpr hf'.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  exact of_isInvertible_mfderiv hn hfn hA

/-- A `C^n` local diffeomorphism at `x` is `C^n` at every point of a neighbourhood of `x`. -/
theorem IsLocalDiffeomorphAt.eventually_contMDiffAt {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y := by
  have ho := hf.localInverse.open_target
  filter_upwards [ho.mem_nhds hf.localInverse_mem_target] with y hy
  exact hf.contMDiffOn_localInverse_target.contMDiffAt (ho.mem_nhds hy)

/-- **Characterisation of local diffeomorphisms at a point.** Let `𝕜` be `ℝ` or `ℂ`, let
`n ∈ ℕ ∪ {∞, ω}` with `n ≥ 1`, and let `M` and `N` be `C^n` manifolds without boundary over `𝕜`,
`M` modelled on a Banach space. A map `f : M → N` is a `C^n` local diffeomorphism at `x` if and
only if it is `C^n` at every point of a neighbourhood of `x` and its manifold derivative at `x`
is invertible. -/
theorem isLocalDiffeomorphAt_iff_eventually_contMDiffAt_and_isInvertible_mfderiv
    [IsRCLikeNormedField 𝕜] [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hn : 1 ≤ n) :
    IsLocalDiffeomorphAt I J n f x ↔
      (∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) ∧ (mfderiv I J f x).IsInvertible :=
  ⟨fun hf ↦ ⟨hf.eventually_contMDiffAt,
      hf.isInvertible_mfderiv (ENat.one_le_iff_ne_zero_withTop.mp hn)⟩,
    fun h ↦ IsLocalDiffeomorphAt.of_isInvertible_mfderiv hn h.1 h.2⟩

/-- **Characterisation of local diffeomorphisms by their derivatives.** Let `𝕜` be `ℝ` or `ℂ`,
let `n ∈ ℕ ∪ {∞, ω}` with `n ≥ 1`, and let `M` and `N` be `C^n` manifolds without boundary over
`𝕜` modelled on Banach spaces. A map `f : M → N` is a `C^n` local diffeomorphism if and only if it
is `C^n` and its manifold derivative is injective and surjective at every point of `M`. -/
theorem isLocalDiffeomorph_iff_contMDiff_and_bijective_mfderiv [IsRCLikeNormedField 𝕜]
    [CompleteSpace E] [CompleteSpace F] [I.Boundaryless] [J.Boundaryless] [IsManifold I n M]
    [IsManifold J n N] {f : M → N} (hn : 1 ≤ n) :
    IsLocalDiffeomorph I J n f ↔
      ContMDiff I J n f ∧ ∀ x, Function.Bijective (mfderiv I J f x) :=
  ⟨fun h ↦ ⟨h.contMDiff, fun x ↦ ((h x).mfderivToContinuousLinearEquiv
      (ENat.one_le_iff_ne_zero_withTop.mp hn)).bijective⟩,
    fun h x ↦ IsLocalDiffeomorphAt.of_bijective_mfderiv hn (Eventually.of_forall h.1) (h.2 x)⟩

/-- **A `C^n` map is a local diffeomorphism if and only if its derivative is everywhere
bijective.** Let `𝕜` be `ℝ` or `ℂ`, let `n ∈ ℕ ∪ {∞, ω}` with `n ≥ 1`, and let `M` and `N` be
`C^n` manifolds without boundary over `𝕜` modelled on Banach spaces. A `C^n` map `f : M → N` is a
`C^n` local diffeomorphism if and only if its manifold derivative is injective and surjective at
every point of `M`. -/
theorem isLocalDiffeomorph_iff_bijective_mfderiv [IsRCLikeNormedField 𝕜] [CompleteSpace E]
    [CompleteSpace F] [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    {f : M → N} (hn : 1 ≤ n) (hf : ContMDiff I J n f) :
    IsLocalDiffeomorph I J n f ↔ ∀ x, Function.Bijective (mfderiv I J f x) :=
  (isLocalDiffeomorph_iff_contMDiff_and_bijective_mfderiv hn).trans (and_iff_right hf)

section FiniteDimensional

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] {f : M → N}

/-- In equal finite dimensions, an injective manifold derivative is bijective. -/
private theorem bijective_mfderiv_of_injective (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 F)
    {x : M} (hinj : Function.Injective (mfderiv I J f x)) :
    Function.Bijective (mfderiv I J f x) := by
  let A : E →L[𝕜] F := mfderiv I J f x
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A : E →ₗ[𝕜] F)) hdim).mp hinj⟩

/-- In equal finite dimensions, a surjective manifold derivative is bijective. -/
private theorem bijective_mfderiv_of_surjective (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 F)
    {x : M} (hsurj : Function.Surjective (mfderiv I J f x)) :
    Function.Bijective (mfderiv I J f x) := by
  let A : E →L[𝕜] F := mfderiv I J f x
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A : E →ₗ[𝕜] F)) hdim).mpr hsurj, hsurj⟩

variable [IsRCLikeNormedField 𝕜] [I.Boundaryless] [J.Boundaryless] [IsManifold I n M]
  [IsManifold J n N]

/-- **Injective derivative in equal dimensions gives a local diffeomorphism.** Let `𝕜` be `ℝ` or
`ℂ`, let `n ∈ ℕ ∪ {∞, ω}` with `n ≥ 1`, and let `M` and `N` be `C^n` manifolds without boundary
over `𝕜` modelled on finite-dimensional spaces of the same dimension. If `f : M → N` is `C^n` at
every point of a neighbourhood of `x ∈ M` and its manifold derivative at `x` is injective, then `f`
is a `C^n` local diffeomorphism at `x`. -/
theorem IsLocalDiffeomorphAt.of_injective_mfderiv
    (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 F) {x : M} (hn : 1 ≤ n)
    (hfn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) (hinj : Function.Injective (mfderiv I J f x)) :
    IsLocalDiffeomorphAt I J n f x := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  exact of_bijective_mfderiv hn hfn (bijective_mfderiv_of_injective hdim hinj)

/-- **Surjective derivative in equal dimensions gives a local diffeomorphism.** Let `𝕜` be `ℝ` or
`ℂ`, let `n ∈ ℕ ∪ {∞, ω}` with `n ≥ 1`, and let `M` and `N` be `C^n` manifolds without boundary
over `𝕜` modelled on finite-dimensional spaces of the same dimension. If `f : M → N` is `C^n` at
every point of a neighbourhood of `x ∈ M` and its manifold derivative at `x` is surjective, then
`f` is a `C^n` local diffeomorphism at `x`. -/
theorem IsLocalDiffeomorphAt.of_surjective_mfderiv
    (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 F) {x : M} (hn : 1 ≤ n)
    (hfn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) (hsurj : Function.Surjective (mfderiv I J f x)) :
    IsLocalDiffeomorphAt I J n f x := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  exact of_bijective_mfderiv hn hfn (bijective_mfderiv_of_surjective hdim hsurj)

/-- **A `C^n` map with everywhere injective derivative between manifolds of the same finite
dimension is a local diffeomorphism.** Let `𝕜` be `ℝ` or `ℂ`, let `n ∈ ℕ ∪ {∞, ω}` with `n ≥ 1`,
and let `M` and `N` be `C^n` manifolds without boundary over `𝕜` modelled on finite-dimensional
spaces of the same dimension. If `f : M → N` is `C^n` and its manifold derivative is injective at
every point, then `f` is a `C^n` local diffeomorphism. -/
theorem IsLocalDiffeomorph.of_injective_mfderiv
    (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 F) (hn : 1 ≤ n) (hf : ContMDiff I J n f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    IsLocalDiffeomorph I J n f := fun x ↦
  IsLocalDiffeomorphAt.of_injective_mfderiv hdim hn (Eventually.of_forall hf) (hinj x)

/-- **A `C^n` map with everywhere surjective derivative between manifolds of the same finite
dimension is a local diffeomorphism.** Let `𝕜` be `ℝ` or `ℂ`, let `n ∈ ℕ ∪ {∞, ω}` with `n ≥ 1`,
and let `M` and `N` be `C^n` manifolds without boundary over `𝕜` modelled on finite-dimensional
spaces of the same dimension. If `f : M → N` is `C^n` and its manifold derivative is surjective
at every point, then `f` is a `C^n` local diffeomorphism. -/
theorem IsLocalDiffeomorph.of_surjective_mfderiv
    (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 F) (hn : 1 ≤ n) (hf : ContMDiff I J n f)
    (hsurj : ∀ x, Function.Surjective (mfderiv I J f x)) :
    IsLocalDiffeomorph I J n f := fun x ↦
  IsLocalDiffeomorphAt.of_surjective_mfderiv hdim hn (Eventually.of_forall hf) (hsurj x)

end FiniteDimensional
