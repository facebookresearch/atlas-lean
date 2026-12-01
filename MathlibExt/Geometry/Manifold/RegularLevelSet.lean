/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import MathlibExt.Analysis.Complex.ContDiffOnPi

-- `HasStrictFDerivAt.implicitFunctionDataOfComplemented` is not `@[expose]` at this Mathlib pin,
-- and the charts below use its base point.
import all Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Regular level sets are manifolds

Let `𝕜` be `ℝ` or `ℂ`, let `E` be a finite-dimensional and `F` a complete normed space over `𝕜`,
and let `f : E → F` be `Cⁿ` (`1 ≤ n`, possibly `n = ∞` or `n = ω`) on an open
set `U` containing the level set `f ⁻¹' {y}`, with surjective derivative `fderiv 𝕜 f x` at every
point `x` of the level set. Given a finite-dimensional normed space `H` with
`dim H + dim F = dim E`, the level set is a `Cⁿ` manifold modelled on `H`, and its inclusion into
`E` is `Cⁿ`:

* `RegularLevelSet.chartedSpace`: the charts, built from the implicit function theorem. At a point
  `a` of the level set, `x ↦ (f x, π (x - a))`, with `π` a continuous projection onto
  `ker (fderiv 𝕜 f a)`, is a local diffeomorphism near `a` (Mathlib's `ImplicitFunctionData`); it
  sends the level set to the slice `{y} × ker (fderiv 𝕜 f a)`, and the chart is the second
  component, read in `H` through a linear isomorphism `ker (fderiv 𝕜 f a) ≃ H`;
* `RegularLevelSet.isManifold`: with these charts, the level set is a `Cⁿ` manifold modelled on
  `H`;
* `RegularLevelSet.contMDiff_val`: the inclusion of the level set into `E` is `Cⁿ`;
* `RegularLevelSet.isManifold_of_differentiableOn`: **regular fibres of holomorphic maps are complex
  manifolds** — for `m ≤ n` and `f : ℂⁿ → ℂᵐ` complex differentiable on an open set containing
  `f ⁻¹' {y}`, with surjective derivative there, the fibre is a smooth complex manifold of
  dimension `n - m`.

The charted-space structure depends on the hypotheses (and on the chosen open set `U`, through the
domains of the charts), so it is a definition rather than an instance; use it with
`letI := RegularLevelSet.chartedSpace …`.

`MathlibExt/Geometry/Manifold/LocalGraph.lean` and `LocalParametrization.lean` describe real regular
level sets locally as graphs and images of immersions, without a manifold structure.
`ComplexPlaneCurve.chartedSpace` (`MathlibExt/Geometry/Manifold/Instances/PlaneCurve.lean`) treats
the special case `E = ℂ × ℂ`, `F = H = ℂ` with charts given by coordinate projections; the
compatibility of the two atlases is not proved here.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), Corollary
  2.6.14 (manifold structure on the fibre, for maps `ℂⁿ → ℂᵐ`).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer (2013), Corollary 5.14.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace RegularLevelSet

variable {𝕜 : Type*} [RCLike 𝕜] {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [FiniteDimensional 𝕜 H]
  {f : E → F} {U : Set E} {y : F} {n : WithTop ℕ∞}

section Charts

variable (hU : IsOpen U) (hfib : f ⁻¹' {y} ⊆ U) (hf : ContDiffOn 𝕜 n f U) (hn : 1 ≤ n)
  (hsurj : ∀ x ∈ f ⁻¹' {y}, Function.Surjective (fderiv 𝕜 f x))
  (hdim : Module.finrank 𝕜 H + Module.finrank 𝕜 F = Module.finrank 𝕜 E)

section Private

variable [CompleteSpace E]

omit [FiniteDimensional 𝕜 E] [CompleteSpace F] [CompleteSpace E] in
include hU hfib hf hn in
/-- `f` is strictly differentiable at the points of the level set. -/
private theorem hasStrictFDerivAt_of_mem (a : f ⁻¹' {y}) :
    HasStrictFDerivAt f (fderiv 𝕜 f a) a := by
  have h : ContDiffAt 𝕜 n f a := hf.contDiffAt (hU.mem_nhds (hfib a.2))
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  exact h.hasStrictFDerivAt ((h.differentiableAt hn0).hasFDerivAt) hn0

include hU hfib hf hn hsurj in
/-- The implicit-function data at a point `a` of the level set: Mathlib's data for a surjective
derivative with complemented kernel, `x ↦ (f x, π (x - a))` with `π` a continuous projection onto
`ker (fderiv 𝕜 f a)`. -/
private def straighteningData (a : f ⁻¹' {y}) : ImplicitFunctionData 𝕜 E F (fderiv 𝕜 f a).ker :=
  (hasStrictFDerivAt_of_mem hU hfib hf hn a).implicitFunctionDataOfComplemented f (fderiv 𝕜 f a)
    (LinearMap.range_eq_top.mpr (hsurj a a.2))
    (fderiv 𝕜 f a).ker_closedComplemented_of_finiteDimensional_range

private theorem contDiffOn_straighteningData (a : f ⁻¹' {y}) :
    ContDiffOn 𝕜 n (straighteningData hU hfib hf hn hsurj a).toOpenPartialHomeomorph U := by
  set P := Classical.choose (fderiv 𝕜 f a).ker_closedComplemented_of_finiteDimensional_range
  have : ⇑(straighteningData hU hfib hf hn hsurj a).toOpenPartialHomeomorph =
      fun x => (f x, P (x - a)) :=
    funext (HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_apply
      (hasStrictFDerivAt_of_mem hU hfib hf hn a) _ _)
  rw [this]
  exact hf.prodMk (P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

/-- The open set of points of `U` where the derivative of the straightening map at `a` is
invertible. -/
private def invertibleLocus (a : f ⁻¹' {y}) : Set E :=
  U ∩ (fun x => fderiv 𝕜 (straighteningData hU hfib hf hn hsurj a).toOpenPartialHomeomorph x) ⁻¹'
    {L | L.IsInvertible}

private theorem isOpen_invertibleLocus (a : f ⁻¹' {y}) :
    IsOpen (invertibleLocus hU hfib hf hn hsurj a) :=
  ((contDiffOn_straighteningData hU hfib hf hn hsurj a).continuousOn_fderiv_of_isOpen hU
    hn).isOpen_inter_preimage hU ContinuousLinearMap.isOpen_setOfPred_isInvertible

/-- The straightening map at `a`, restricted to `invertibleLocus`. -/
private def straighten (a : f ⁻¹' {y}) : OpenPartialHomeomorph E (F × (fderiv 𝕜 f a).ker) :=
  (straighteningData hU hfib hf hn hsurj a).toOpenPartialHomeomorph.restrOpen _
    (isOpen_invertibleLocus hU hfib hf hn hsurj a)

private theorem straighten_apply_fst (a : f ⁻¹' {y}) (x : E) :
    (straighten hU hfib hf hn hsurj a x).1 = f x :=
  (hasStrictFDerivAt_of_mem hU hfib hf hn a).implicitToOpenPartialHomeomorphOfComplemented_fst
    _ _ x

private theorem mem_straighten_source (a : f ⁻¹' {y}) :
    (a : E) ∈ (straighten hU hfib hf hn hsurj a).source := by
  rw [straighten, OpenPartialHomeomorph.restrOpen_source]
  refine ⟨(straighteningData hU hfib hf hn hsurj a).pt_mem_toOpenPartialHomeomorph_source,
    hfib a.2, ?_⟩
  have h := (straighteningData hU hfib hf hn hsurj a).isInvertible_fderiv_prodFun
  rwa [← ImplicitFunctionData.toOpenPartialHomeomorph_coe] at h

private theorem straighten_source_subset (a : f ⁻¹' {y}) :
    (straighten hU hfib hf hn hsurj a).source ⊆ invertibleLocus hU hfib hf hn hsurj a := by
  intro x hx
  rw [straighten, OpenPartialHomeomorph.restrOpen_source] at hx
  exact hx.2

private theorem straighten_symm_mem (a : f ⁻¹' {y}) (q : (fderiv 𝕜 f a).ker)
    (hq : (y, q) ∈ (straighten hU hfib hf hn hsurj a).target) :
    (straighten hU hfib hf hn hsurj a).symm (y, q) ∈ f ⁻¹' {y} := by
  rw [mem_preimage, mem_singleton_iff, ← straighten_apply_fst hU hfib hf hn hsurj a,
    (straighten hU hfib hf hn hsurj a).right_inv hq]

/-- The straightening map is `Cⁿ` at the points of its source, with invertible derivative, so its
inverse is `Cⁿ` on its target. -/
private theorem contDiffAt_straighten_symm (a : f ⁻¹' {y}) {p : F × (fderiv 𝕜 f a).ker}
    (hp : p ∈ (straighten hU hfib hf hn hsurj a).target) :
    ContDiffAt 𝕜 n (straighten hU hfib hf hn hsurj a).symm p := by
  set φ := straighten hU hfib hf hn hsurj a
  have hx : φ.symm p ∈ invertibleLocus hU hfib hf hn hsurj a :=
    straighten_source_subset hU hfib hf hn hsurj a (φ.map_target hp)
  obtain ⟨D, hD⟩ := hx.2
  have hcd : ContDiffAt 𝕜 n φ (φ.symm p) :=
    (contDiffOn_straighteningData hU hfib hf hn hsurj a).contDiffAt (hU.mem_nhds hx.1)
  have hderiv : HasFDerivAt φ (D : E →L[𝕜] F × (fderiv 𝕜 f a).ker) (φ.symm p) := by
    have h := (hcd.differentiableAt (by rintro rfl; simp at hn)).hasFDerivAt
    exact hD ▸ h
  exact φ.contDiffAt_symm hp hderiv hcd

include hdim in
/-- A linear isomorphism from `ker (fderiv 𝕜 f a)` onto the model space `H`. -/
private def kerEquiv (a : f ⁻¹' {y}) : (fderiv 𝕜 f a).ker ≃L[𝕜] H := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (fderiv 𝕜 f a : E →ₗ[𝕜] F)
  rw [LinearMap.range_eq_top.mpr (hsurj a a.2), finrank_top] at hsum
  exact ContinuousLinearEquiv.ofFinrankEq (by omega)

/-- The chart of the level set at `a`: the second component of the straightening map at `a`, read
in `H`. Its inverse sends `z` to `φₐ⁻¹ (y, z)`, for `z` in the target. -/
private def levelSetChart (a : f ⁻¹' {y}) : OpenPartialHomeomorph (f ⁻¹' {y}) H := by
  classical
  set φ := straighten hU hfib hf hn hsurj a
  set e := kerEquiv hsurj hdim a
  have hpair : ∀ x : f ⁻¹' {y}, (y, e.symm (e (φ x).2)) = φ x := fun x => by
    refine Prod.ext ?_ (by simp)
    rw [straighten_apply_fst]
    exact x.2.symm
  exact
  { toFun := fun x => e (φ x).2
    invFun := fun z => if h : (y, e.symm z) ∈ φ.target then
        ⟨φ.symm (y, e.symm z), straighten_symm_mem hU hfib hf hn hsurj a _ h⟩ else a
    source := Subtype.val ⁻¹' φ.source
    target := (fun z => (y, e.symm z)) ⁻¹' φ.target
    map_source' := fun x hx => by
      change (y, e.symm (e (φ x).2)) ∈ φ.target
      rw [hpair]
      exact φ.map_source hx
    map_target' := fun z hz => by
      change (y, e.symm z) ∈ φ.target at hz
      simp only [hz, ↓reduceDIte]
      exact φ.map_target hz
    left_inv' := fun x hx => by
      have hmem : (y, e.symm (e (φ x).2)) ∈ φ.target := by
        rw [hpair]
        exact φ.map_source hx
      simp only [hmem, ↓reduceDIte]
      apply Subtype.ext
      change φ.symm (y, e.symm (e (φ x).2)) = x
      rw [hpair]
      exact φ.left_inv hx
    right_inv' := fun z hz => by
      change (y, e.symm z) ∈ φ.target at hz
      simp only [hz, ↓reduceDIte, φ.right_inv hz, ContinuousLinearEquiv.apply_symm_apply]
    open_source := φ.open_source.preimage continuous_subtype_val
    open_target := φ.open_target.preimage (continuous_const.prodMk e.symm.continuous)
    continuousOn_toFun := e.continuous.comp_continuousOn
      (continuous_snd.comp_continuousOn (φ.continuousOn.comp continuous_subtype_val.continuousOn
        fun _ hx => hx))
    continuousOn_invFun := by
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
      refine (φ.continuousOn_symm.comp (continuous_const.prodMk e.symm.continuous).continuousOn
        fun _ hz => hz).congr fun z hz => ?_
      change (y, e.symm z) ∈ φ.target at hz
      simp [hz] }

private theorem levelSetChart_apply (a x : f ⁻¹' {y}) :
    levelSetChart hU hfib hf hn hsurj hdim a x =
      kerEquiv hsurj hdim a ((straighten hU hfib hf hn hsurj a x).2) :=
  rfl

private theorem levelSetChart_symm_val (a : f ⁻¹' {y}) {z : H}
    (hz : z ∈ (levelSetChart hU hfib hf hn hsurj hdim a).target) :
    ((levelSetChart hU hfib hf hn hsurj hdim a).symm z : E) =
      (straighten hU hfib hf hn hsurj a).symm (y, (kerEquiv hsurj hdim a).symm z) := by
  classical
  have hz' : (y, (kerEquiv hsurj hdim a).symm z) ∈
      (straighten hU hfib hf hn hsurj a).target := hz
  change ((if h : (y, (kerEquiv hsurj hdim a).symm z) ∈
      (straighten hU hfib hf hn hsurj a).target then _ else a : f ⁻¹' {y}) : E) = _
  simp only [hz', ↓reduceDIte]

/-- The inverse of a chart, followed by the inclusion, is `Cⁿ` on the chart's target. -/
private theorem contDiffAt_levelSetChart_symm_val (a : f ⁻¹' {y}) {z : H}
    (hz : z ∈ (levelSetChart hU hfib hf hn hsurj hdim a).target) :
    ContDiffAt 𝕜 n (fun z => (straighten hU hfib hf hn hsurj a).symm
      (y, (kerEquiv hsurj hdim a).symm z)) z :=
  (contDiffAt_straighten_symm hU hfib hf hn hsurj a hz).comp z
    ((contDiffAt_const.prodMk (kerEquiv hsurj hdim a).symm.contDiff.contDiffAt))

private theorem levelSetChart_self (a : f ⁻¹' {y}) :
    levelSetChart hU hfib hf hn hsurj hdim a a = 0 := by
  rw [levelSetChart_apply]
  have h := HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_self
    (hasStrictFDerivAt_of_mem hU hfib hf hn a) (LinearMap.range_eq_top.mpr (hsurj a a.2))
    (fderiv 𝕜 f a).ker_closedComplemented_of_finiteDimensional_range
  change kerEquiv hsurj hdim a ((straighteningData hU hfib hf hn hsurj a).toOpenPartialHomeomorph
    a).2 = 0
  rw [straighteningData, ← HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented, h,
    map_zero]

end Private

/-- Let `𝕜` be `ℝ` or `ℂ`, `E` a finite-dimensional and `F` a complete normed space over
`𝕜`, `f : E → F` a map that is `Cⁿ` (`1 ≤ n`) on an open set `U ⊇ f ⁻¹' {y}` with `fderiv 𝕜 f x`
surjective at every point `x` of `f ⁻¹' {y}`, and `H` a finite-dimensional normed space with
`dim H + dim F = dim E`. This is the charted-space structure on the level set `f ⁻¹' {y}`,
modelled on `H`, whose chart at a point `a` is `x ↦ e (π (x - a))`, where `π` is a continuous
projection of `E` onto `ker (fderiv 𝕜 f a)` and `e : ker (fderiv 𝕜 f a) ≃ H` a linear
isomorphism. Its domain is a neighbourhood of `a` in the level set on which
`x ↦ (f x, π (x - a))` is a homeomorphism onto its image with invertible derivative. -/
@[no_expose, instance_reducible]
def chartedSpace : ChartedSpace H (f ⁻¹' {y}) :=
  haveI := FiniteDimensional.completeSpace 𝕜 E
  { atlas := range (levelSetChart hU hfib hf hn hsurj hdim)
    chartAt := levelSetChart hU hfib hf hn hsurj hdim
    mem_chart_source a := mem_straighten_source hU hfib hf hn hsurj a
    chart_mem_atlas a := mem_range_self a }

/-- Let `𝕜` be `ℝ` or `ℂ`, `E` a finite-dimensional and `F` a complete normed space over
`𝕜`, `f : E → F` a map that is `Cⁿ` (`1 ≤ n`) on an open set `U ⊇ f ⁻¹' {y}` with `fderiv 𝕜 f x`
surjective at every point `x` of `f ⁻¹' {y}`, and `H` a finite-dimensional normed space with
`dim H + dim F = dim E`. Then the chart at a point `a` of the level set, for the charts of
`RegularLevelSet.chartedSpace`, sends `a` to `0`. -/
theorem chartAt_self_eq_zero (a : f ⁻¹' {y}) :
    (letI := chartedSpace hU hfib hf hn hsurj hdim; chartAt H a a) = 0 := by
  have := FiniteDimensional.completeSpace 𝕜 E
  exact levelSetChart_self hU hfib hf hn hsurj hdim a

/-- **Regular level sets are manifolds.** Let `f : E → F` be `Cⁿ` (`1 ≤ n`) on an open set `U`
containing `f ⁻¹' {y}`, with surjective derivative at every point of `f ⁻¹' {y}`, and let `H` be
a finite-dimensional normed space with `dim H + dim F = dim E` (with `E` finite-dimensional and `F`
complete, over `𝕜 = ℝ` or `ℂ`). Then, with the charts of
`RegularLevelSet.chartedSpace`, the level set `f ⁻¹' {y}` is a `Cⁿ` manifold modelled on `H`. -/
theorem isManifold :
    letI := chartedSpace hU hfib hf hn hsurj hdim; IsManifold 𝓘(𝕜, H) n (f ⁻¹' {y}) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  let := chartedSpace hU hfib hf hn hsurj hdim
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, Function.id_comp, Function.comp_id]
  set T := (levelSetChart hU hfib hf hn hsurj hdim a).symm.trans
    (levelSetChart hU hfib hf hn hsurj hdim b)
  change ContDiffOn 𝕜 n T T.source
  rw [T.open_source.contDiffOn_iff]
  intro z hz
  have hz' : z ∈ (levelSetChart hU hfib hf hn hsurj hdim a).target ∧
      (levelSetChart hU hfib hf hn hsurj hdim a).symm z ∈
        (levelSetChart hU hfib hf hn hsurj hdim b).source := by
    simpa [T, OpenPartialHomeomorph.trans_source] using hz
  -- The transition agrees near `z` with a composite of `Cⁿ` maps of the ambient spaces.
  set g : H → H := fun z => kerEquiv hsurj hdim b
    ((straighten hU hfib hf hn hsurj b ((straighten hU hfib hf hn hsurj a).symm
      (y, (kerEquiv hsurj hdim a).symm z))).2)
  have hx0 : (straighten hU hfib hf hn hsurj a).symm
      (y, (kerEquiv hsurj hdim a).symm z) ∈ U := by
    rw [← levelSetChart_symm_val hU hfib hf hn hsurj hdim a hz'.1]
    exact hfib (Subtype.prop _)
  have hg : ContDiffAt 𝕜 n g z := by
    have hb : ContDiffAt 𝕜 n (straighten hU hfib hf hn hsurj b) _ :=
      (contDiffOn_straighteningData hU hfib hf hn hsurj b).contDiffAt (hU.mem_nhds hx0)
    exact (kerEquiv hsurj hdim b).contDiff.contDiffAt.comp z
      (contDiffAt_snd.comp z
        (hb.comp z (contDiffAt_levelSetChart_symm_val hU hfib hf hn hsurj hdim a hz'.1)))
  refine hg.congr_of_eventuallyEq (eventually_of_mem (T.open_source.mem_nhds hz) fun z' hz'T => ?_)
  have h' : z' ∈ (levelSetChart hU hfib hf hn hsurj hdim a).target := by
    simpa [T, OpenPartialHomeomorph.trans_source] using (show z' ∈ T.source from hz'T) |>.1
  simp only [T, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  rw [levelSetChart_apply, levelSetChart_symm_val hU hfib hf hn hsurj hdim a h']

/-- Let `𝕜` be `ℝ` or `ℂ`, `E` a finite-dimensional and `F` a complete normed space over
`𝕜`, `f : E → F` a map that is `Cⁿ` (`1 ≤ n`) on an open set `U ⊇ f ⁻¹' {y}` with `fderiv 𝕜 f x`
surjective at every point `x` of `f ⁻¹' {y}`, and `H` a finite-dimensional normed space with
`dim H + dim F = dim E`. Then the inclusion of the level set `f ⁻¹' {y}` into `E` is `Cⁿ`, for
the charts of `RegularLevelSet.chartedSpace` (which make the level set a `Cⁿ` manifold,
`RegularLevelSet.isManifold`). -/
theorem contMDiff_val :
    letI := chartedSpace hU hfib hf hn hsurj hdim
    ContMDiff 𝓘(𝕜, H) 𝓘(𝕜, E) n (Subtype.val : f ⁻¹' {y} → E) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  let := chartedSpace hU hfib hf hn hsurj hdim
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv,
    PartialEquiv.refl_coe, PartialEquiv.coe_trans, PartialEquiv.coe_trans_symm,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, range_id, Function.id_comp, Function.comp_id,
    ModelWithCorners.toPartialEquiv_coe,
    ModelWithCorners.toPartialEquiv_coe_symm]
  change ContDiffWithinAt 𝕜 n (fun z => ((levelSetChart hU hfib hf hn hsurj hdim x).symm z : E))
    univ (levelSetChart hU hfib hf hn hsurj hdim x x)
  rw [contDiffWithinAt_univ]
  have hz : levelSetChart hU hfib hf hn hsurj hdim x x ∈
      (levelSetChart hU hfib hf hn hsurj hdim x).target :=
    (levelSetChart hU hfib hf hn hsurj hdim x).map_source
      (mem_straighten_source hU hfib hf hn hsurj x)
  refine (contDiffAt_levelSetChart_symm_val hU hfib hf hn hsurj hdim x hz).congr_of_eventuallyEq
    (eventually_of_mem ((levelSetChart hU hfib hf hn hsurj hdim x).open_target.mem_nhds hz)
      fun z hz' => levelSetChart_symm_val hU hfib hf hn hsurj hdim x hz')

end Charts

/-- **Regular fibres of holomorphic maps are complex manifolds.** Let `m ≤ n` and let
`f : ℂⁿ → ℂᵐ` be complex differentiable on an open set `U` containing the fibre `f ⁻¹' {y}`, with
surjective derivative at every point of the fibre. Then the fibre is a smooth complex manifold of
dimension `n - m`, modelled on `ℂⁿ⁻ᵐ`, with the charts of `RegularLevelSet.chartedSpace`. -/
theorem isManifold_of_differentiableOn {n m : ℕ} (hmn : m ≤ n) {f : (Fin n → ℂ) → (Fin m → ℂ)}
    {U : Set (Fin n → ℂ)} {y : Fin m → ℂ} (hU : IsOpen U) (hfib : f ⁻¹' {y} ⊆ U)
    (hf : DifferentiableOn ℂ f U)
    (hsurj : ∀ x ∈ f ⁻¹' {y}, Function.Surjective (fderiv ℂ f x)) :
    letI := chartedSpace (H := Fin (n - m) → ℂ) hU hfib
      (Complex.contDiffOn_infty_of_differentiableOn_pi hU hf) (by simp) hsurj
      (by simp only [Module.finrank_fin_fun]; omega)
    IsManifold 𝓘(ℂ, Fin (n - m) → ℂ) ∞ (f ⁻¹' {y}) :=
  isManifold _ _ _ _ _ _

end RegularLevelSet
