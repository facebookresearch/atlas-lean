/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.IntegralCurve.Maximal

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-!
# The domain of the maximal flow

Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold `M` without boundary, modelled on a
real Banach space. Using the maximal integral curves `maximalMIntegralCurve v p`, their domains
`maximalMIntegralCurveDomain v p`, and the maximal flow `maximalMFlow v` with domain
`maximalMFlowDomain v` from `MathlibExt.Geometry.Manifold.IntegralCurve.Maximal`, this file proves:

## Main results

* `exists_mem_nhds_Ioo_prod_subset_maximalMFlowDomain`: every point `q` has a neighbourhood `W`
  and an `ε > 0` such that `Ioo (-ε) ε ×ˢ W ⊆ maximalMFlowDomain v` and `maximalMFlow v` is
  continuous there. It comes from Mathlib's Picard-Lindelöf theorem with continuous dependence
  (`IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn`) applied in an
  extended chart.
* `isOpen_maximalMFlowDomain` and `continuousOn_maximalMFlow`: the flow domain is open in `ℝ × M`
  and the maximal flow is continuous on it.
* `exists_pos_forall_Ioo_subset_maximalMIntegralCurveDomain`: integral curves starting in a compact
  set exist on a common interval `Ioo (-ε) ε`.
* `exists_ge_maximalMIntegralCurve_notMem_of_bddAbove` and
  `exists_le_maximalMIntegralCurve_notMem_of_bddBelow` (escape lemma): if the domain of the
  maximal integral curve through `p` is bounded above (below), the curve is outside every compact
  set at some time after (before) any given time of the domain.
* `maximalMIntegralCurveDomain_eq_univ_of_hasCompactSupport` and
  `maximalMFlowDomain_eq_univ_of_compactSpace`: compactly supported vector fields, and all vector
  fields on compact manifolds, are complete.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013: Theorem 9.12 (openness
  of the flow domain and continuity of the flow), Theorem 9.16, Corollary 9.17 and Lemma 9.19.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set Function Filter
open scoped Topology Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

/-! ### Integral curves from solutions in a chart -/

variable (v) in
/-- The vector field `v` written in the extended chart at `q`: at `y` it is the coordinate
expression in the chart at `q` of the vector `v x`, where `x` is the point with coordinates
`y`. -/
private def chartField (q : M) (y : E) : E :=
  tangentCoordChange I ((extChartAt I q).symm y) q ((extChartAt I q).symm y)
    (v ((extChartAt I q).symm y))

/-- If `α` solves the equation of `v` written in the extended chart at `q` at time `t`, and `α t`
lies in the interior of the target of that chart, then `(extChartAt I q).symm ∘ α` is tangent to
`v` at `t`. The derivative computation follows the one in Mathlib's
`exists_isMIntegralCurveAt_of_contMDiffAt`. -/
private lemma hasMFDerivAt_extChartAt_symm_comp {q : M} {α : ℝ → E} {t : ℝ}
    (hα : HasDerivAt α (chartField v q (α t)) t)
    (hint : α t ∈ interior (extChartAt I q).target) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I ((extChartAt I q).symm ∘ α) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I q).symm (α t)))) := by
  set φ := extChartAt I q
  set x := φ.symm (α t)
  have htgt : α t ∈ φ.target := interior_subset hint
  have hxq : x ∈ (extChartAt I q).source := φ.map_target htgt
  have hxx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hφx : φ x = α t := φ.right_inv htgt
  -- the change of coordinates from the chart at `q` to the chart at `x`
  have hrange : range I ∈ 𝓝 (α t) :=
    mem_of_superset (isOpen_interior.mem_nhds hint)
      (interior_subset.trans (extChartAt_target_subset_range q))
  have hchange : HasFDerivAt (extChartAt I x ∘ φ.symm) (tangentCoordChange I q x x) (α t) := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := I) (x := q) (y := x) (z := x) ⟨hxq, hxx⟩
    rw [show extChartAt I q x = α t from hφx] at h
    exact h.hasFDerivAt hrange
  have hcomp := hchange.comp_hasDerivAt t hα
  have hval : tangentCoordChange I q x x (chartField v q (α t)) = v x := by
    exact (tangentCoordChange_comp (I := I) (w := x) (x := q) (y := x) (z := x) (v := v x)
      ⟨⟨hxx, hxq⟩, hxx⟩).trans (tangentCoordChange_self hxx)
  rw [hval] at hcomp
  refine ⟨(continuousAt_extChartAt_symm'' htgt).comp hα.continuousAt, ?_⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ]
  exact hcomp.hasFDerivAt

variable [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]

/-! ### Local flows -/

/-- **Local flow.** Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold without boundary
modelled on a real Banach space. Every point `q` has a neighbourhood `W` and an `ε > 0` such that
`Ioo (-ε) ε ×ˢ W` is contained in `maximalMFlowDomain v` and `maximalMFlow v` is continuous on
it. -/
theorem exists_mem_nhds_Ioo_prod_subset_maximalMFlowDomain
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (q : M) :
    ∃ W ∈ 𝓝 q, ∃ ε > 0, Ioo (-ε) ε ×ˢ W ⊆ maximalMFlowDomain v ∧
      ContinuousOn (maximalMFlow v) (Ioo (-ε) ε ×ˢ W) := by
  set φ := extChartAt I q
  have hq : I.IsInteriorPoint q := BoundarylessManifold.isInteriorPoint
  have hint : φ q ∈ interior φ.target := (I.isInteriorPoint_iff).mp hq
  -- the vector field in the chart is `C¹` at `φ q`, so the Picard-Lindelöf theorem applies
  have hF : ContDiffAt ℝ 1 (chartField v q) (φ q) :=
    ((contMDiffAt_iff.mp (hv q)).2.contDiffAt (range_mem_nhds_isInteriorPoint hq)).snd
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hF
  obtain ⟨α, hα, hαc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  set D := Metric.closedBall (φ q) r ×ˢ Icc (0 - ε) (0 + ε)
  have hα0 : α (φ q, 0) = φ q := (hα (φ q) (Metric.mem_closedBall_self r.2)).1
  have hqD : (φ q, (0 : ℝ)) ∈ D :=
    ⟨Metric.mem_closedBall_self r.2, by simp [hε.le]⟩
  -- the local flow stays in the interior of the chart target on a small box
  have hpre : α ⁻¹' interior φ.target ∈ 𝓝[D] (φ q, 0) :=
    hαc _ hqD (isOpen_interior.mem_nhds (by rwa [hα0]))
  obtain ⟨u, hu, hqu, hsub⟩ := mem_nhdsWithin.mp hpre
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hu _ hqu
  set δ := min ρ ε
  set r' := min ρ (r : ℝ)
  have hδ : 0 < δ := lt_min hρ hε
  have hr' : 0 < r' := lt_min hρ hr
  set W := φ.source ∩ φ ⁻¹' Metric.ball (φ q) r'
  have hW : W ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds q)
    ((continuousAt_extChartAt q).preimage_mem_nhds (Metric.ball_mem_nhds _ hr'))
  have hmem : ∀ x ∈ W, ∀ t ∈ Ioo (-δ) δ, (φ x, t) ∈ D ∧ α (φ x, t) ∈ interior φ.target := by
    intro x hx t ht
    have hxr : dist (φ x) (φ q) < r' := hx.2
    have hD : (φ x, t) ∈ D :=
      ⟨Metric.mem_closedBall.mpr (hxr.le.trans (min_le_right _ _)),
        by constructor <;> linarith [ht.1, ht.2, min_le_right ρ ε]⟩
    refine ⟨hD, hsub ⟨hball ?_, hD⟩⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hxr.trans_le (min_le_left _ _), ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left ρ ε]
  -- the curves `t ↦ φ.symm (α (φ x, t))` are integral curves of `v`
  have hcurve : ∀ x ∈ W, IsMIntegralCurveOn (fun t ↦ φ.symm (α (φ x, t))) v (Ioo (-δ) δ) := by
    intro x hx t ht
    have hxr : φ x ∈ Metric.closedBall (φ q) r := (hmem x hx t ht).1.1
    have hd : HasDerivAt (fun t ↦ α (φ x, t)) (chartField v q (α (φ x, t))) t :=
      ((hα (φ x) hxr).2 t (hmem x hx t ht).1.2).hasDerivAt (Icc_mem_nhds
        (by linarith [ht.1, min_le_right ρ ε]) (by linarith [ht.2, min_le_right ρ ε]))
    exact (hasMFDerivAt_extChartAt_symm_comp hd (hmem x hx t ht).2).hasMFDerivWithinAt
  have hstart : ∀ x ∈ W, φ.symm (α (φ x, 0)) = x := fun x hx ↦ by
    have hxr : φ x ∈ Metric.closedBall (φ q) r :=
      (hmem x hx 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).1.1
    rw [(hα (φ x) hxr).1]
    exact φ.left_inv hx.1
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hdom : ∀ x ∈ W, Ioo (-δ) δ ⊆ maximalMIntegralCurveDomain v x := fun x hx ↦
    subset_maximalMIntegralCurveDomain isOpen_Ioo ordConnected_Ioo h0 (hstart x hx)
      (hcurve x hx)
  have heq : ∀ x ∈ W, EqOn (maximalMIntegralCurve v x) (fun t ↦ φ.symm (α (φ x, t)))
      (Ioo (-δ) δ) := fun x hx ↦
    eqOn_maximalMIntegralCurve hv isOpen_Ioo ordConnected_Ioo h0 (hstart x hx) (hcurve x hx)
  refine ⟨W, hW, δ, hδ, fun q' hq' ↦ hdom q'.2 hq'.2 hq'.1, ?_⟩
  have hcont : ContinuousOn (fun q' : ℝ × M ↦ φ.symm (α (φ q'.2, q'.1))) (Ioo (-δ) δ ×ˢ W) := by
    refine (continuousOn_extChartAt_symm q).comp (hαc.comp ?_ fun q' hq' ↦
      (hmem q'.2 hq'.2 q'.1 hq'.1).1) fun q' hq' ↦ interior_subset (hmem q'.2 hq'.2 q'.1 hq'.1).2
    exact ((continuousOn_extChartAt q).comp (continuousOn_snd (s := Ioo (-δ) δ ×ˢ W))
      fun q' hq' ↦ hq'.2.1).prodMk continuousOn_fst
  exact hcont.congr fun q' hq' ↦ heq q'.2 hq'.2 hq'.1

/-! ### Openness of the flow domain and continuity of the flow -/

/-- Every point `(s, p)` of `maximalMFlowDomain v` has a neighbourhood contained in
`maximalMFlowDomain v` on which `maximalMFlow v` is continuous. The set of times `s` for which
this holds is open and closed in the interval `maximalMIntegralCurveDomain v p`, and contains
`0`. -/
private lemma exists_mem_nhds_subset_maximalMFlowDomain
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {s : ℝ} {p : M}
    (hs : (s, p) ∈ maximalMFlowDomain v) :
    ∃ U ∈ 𝓝 (s, p), U ⊆ maximalMFlowDomain v ∧ ContinuousOn (maximalMFlow v) U := by
  set J := maximalMIntegralCurveDomain v p
  set A := {s : ℝ | ∃ U ∈ 𝓝 (s, p), U ⊆ maximalMFlowDomain v ∧ ContinuousOn (maximalMFlow v) U}
  have hJ : IsOpen J := isOpen_maximalMIntegralCurveDomain v p
  have hA : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun s ⟨U, hU, hUD, hUc⟩ ↦ ?_
    have hint : interior U ∈ 𝓝 (s, p) := interior_mem_nhds.mpr hU
    have hpre : (fun s' ↦ (s', p)) ⁻¹' interior U ∈ 𝓝 s :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hint
    filter_upwards [hpre] with s' hs'
    exact ⟨interior U, isOpen_interior.mem_nhds hs', interior_subset.trans hUD,
      hUc.mono interior_subset⟩
  have h0 : (0 : ℝ) ∈ J ∩ A := by
    obtain ⟨W, hW, ε, hε, hsub, hcont⟩ := exists_mem_nhds_Ioo_prod_subset_maximalMFlowDomain hv p
    exact ⟨zero_mem_maximalMIntegralCurveDomain_of_contMDiffAt (hv p),
      Ioo (-ε) ε ×ˢ W, prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) hW, hsub, hcont⟩
  have hclosed : closure A ∩ J ⊆ A := by
    rintro s ⟨hsA, hsJ⟩
    set γ := maximalMIntegralCurve v p
    obtain ⟨W, hW, δ, hδ, hsub, hcont⟩ :=
      exists_mem_nhds_Ioo_prod_subset_maximalMFlowDomain hv (γ s)
    have hγ : ContinuousAt γ s :=
      ((isMIntegralCurveOn_maximalMIntegralCurve hv p).continuousOn s hsJ).continuousAt
        (hJ.mem_nhds hsJ)
    have hW₀ : interior W ∈ 𝓝 (γ s) := interior_mem_nhds.mpr hW
    have hV : Ioo (s - δ / 2) (s + δ / 2) ∩ γ ⁻¹' interior W ∩ J ∈ 𝓝 s :=
      inter_mem (inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (hγ.preimage_mem_nhds hW₀))
        (hJ.mem_nhds hsJ)
    obtain ⟨s', ⟨⟨hs's, hs'W⟩, hs'J⟩, U, hU, hUD, hUc⟩ := mem_closure_iff_nhds.mp hsA _ hV
    -- the points `x` near `p` with `(s', x)` in the interior of `U` and flowing into `W`
    set U' := interior U
    have hU' : U' ∈ 𝓝 (s', p) := interior_mem_nhds.mpr hU
    have hslice : Continuous fun x : M ↦ (s', x) := continuous_const.prodMk continuous_id
    set P := (fun x : M ↦ (s', x)) ⁻¹' U'
    have hPo : IsOpen P := isOpen_interior.preimage hslice
    have hθP : ContinuousOn (fun x ↦ maximalMFlow v (s', x)) P := fun x hx ↦
      ((hUc.mono interior_subset).continuousAt (isOpen_interior.mem_nhds hx)).comp
        hslice.continuousAt |>.continuousWithinAt
    set Wp := P ∩ (fun x ↦ maximalMFlow v (s', x)) ⁻¹' interior W
    have hWp : Wp ∈ 𝓝 p :=
      (hθP.isOpen_inter_preimage hPo isOpen_interior).mem_nhds
        ⟨mem_of_mem_nhds (hslice.continuousAt.preimage_mem_nhds hU'), hs'W⟩
    refine ⟨Ioo (s - δ / 2) (s + δ / 2) ×ˢ Wp,
      prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) hWp, ?_, ?_⟩
    · -- membership through the composition of flow maps
      rintro ⟨τ, x⟩ ⟨hτ, hx⟩
      have hs'x : (s', x) ∈ maximalMFlowDomain v := hUD (interior_subset hx.1)
      have hbox : (τ - s', maximalMFlow v (s', x)) ∈ maximalMFlowDomain v :=
        hsub ⟨⟨by linarith [hτ.1, hs's.2], by linarith [hτ.2, hs's.1]⟩, interior_subset hx.2⟩
      have h := (mem_maximalMFlowDomain_maximalMFlow_iff hv hs'x).mp hbox
      rwa [sub_add_cancel] at h
    · -- continuity through the composition of flow maps
      have hg : ContinuousOn (fun q : ℝ × M ↦ maximalMFlow v (q.1 - s', maximalMFlow v (s', q.2)))
          (Ioo (s - δ / 2) (s + δ / 2) ×ˢ Wp) := by
        refine hcont.comp ((continuousOn_fst.sub continuousOn_const).prodMk
          (hθP.comp continuousOn_snd fun q hq ↦ hq.2.1)) fun q hq ↦ ?_
        exact ⟨⟨by linarith [hq.1.1, hs's.2], by linarith [hq.1.2, hs's.1]⟩,
          interior_subset hq.2.2⟩
      refine hg.congr fun q hq ↦ ?_
      have hs'x : (s', q.2) ∈ maximalMFlowDomain v := hUD (interior_subset hq.2.1)
      have hbox : (q.1 - s', maximalMFlow v (s', q.2)) ∈ maximalMFlowDomain v :=
        hsub ⟨⟨by linarith [hq.1.1, hs's.2], by linarith [hq.1.2, hs's.1]⟩,
          interior_subset hq.2.2⟩
      have hq' := (mem_maximalMFlowDomain_maximalMFlow_iff hv hs'x).mp hbox
      have h := maximalMFlow_add hv hs'x hq'
      rw [sub_add_cancel] at h
      exact h.symm
  exact (convex_maximalMIntegralCurveDomain v p).isPreconnected.subset_of_closure_inter_subset hA
    ⟨0, h0⟩ hclosed hs

/-- **The flow domain is open.** Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold
without boundary modelled on a real Banach space. Then `maximalMFlowDomain v` is open in
`ℝ × M`. This is part of Lee, Theorem 9.12. -/
theorem isOpen_maximalMFlowDomain (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    IsOpen (maximalMFlowDomain v) :=
  isOpen_iff_mem_nhds.mpr fun q hq ↦
    let ⟨_, hU, hUD, _⟩ := exists_mem_nhds_subset_maximalMFlowDomain hv (s := q.1) (p := q.2) hq
    mem_of_superset hU hUD

/-- **The flow is continuous.** Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold without
boundary modelled on a real Banach space. Then `maximalMFlow v` is continuous on
`maximalMFlowDomain v`. This is part of Lee, Theorem 9.12. -/
theorem continuousOn_maximalMFlow (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ContinuousOn (maximalMFlow v) (maximalMFlowDomain v) := fun q hq ↦
  let ⟨_, hU, _, hUc⟩ := exists_mem_nhds_subset_maximalMFlowDomain hv (s := q.1) (p := q.2) hq
  (hUc.continuousAt hU).continuousWithinAt

/-! ### Uniform existence time, escape lemma and complete vector fields -/

/-- **Uniform existence time on a compact set.** Let `v` be a `C¹` vector field on a Hausdorff
`C¹` manifold without boundary modelled on a real Banach space, and let `K ⊆ M` be compact. There
is `ε > 0` such that `Ioo (-ε) ε ⊆ maximalMIntegralCurveDomain v x` for every `x ∈ K`. -/
theorem exists_pos_forall_Ioo_subset_maximalMIntegralCurveDomain
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {K : Set M} (hK : IsCompact K) :
    ∃ ε > 0, ∀ x ∈ K, Ioo (-ε) ε ⊆ maximalMIntegralCurveDomain v x := by
  choose W hW ε hε hsub _ using exists_mem_nhds_Ioo_prod_subset_maximalMFlowDomain hv
  obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover W fun x _ ↦ hW x
  rcases t.eq_empty_or_nonempty with rfl | ht
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    simpa using hKt hx
  obtain ⟨q₀, -, hq₀⟩ := t.exists_min_image ε ht
  refine ⟨ε q₀, hε q₀, fun x hx τ hτ ↦ ?_⟩
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hKt hx)
  have hle := hq₀ q hq
  exact hsub q (show (τ, x) ∈ Ioo (-ε q) (ε q) ×ˢ W q from
    ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hxq⟩)

/-- **Escape lemma, forward in time.** Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold
without boundary modelled on a real Banach space. If `maximalMIntegralCurveDomain v p` is bounded
above, then for every compact `K ⊆ M` and every `t₀` in that domain, the maximal integral curve
through `p` is outside `K` at some time `t ≥ t₀` of the domain. This is Lee, Lemma 9.19 (forward
in time). -/
theorem exists_ge_maximalMIntegralCurve_notMem_of_bddAbove
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {p : M} {K : Set M}
    (hK : IsCompact K) (hbdd : BddAbove (maximalMIntegralCurveDomain v p)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ maximalMIntegralCurveDomain v p) :
    ∃ t ∈ maximalMIntegralCurveDomain v p, t₀ ≤ t ∧ maximalMIntegralCurve v p t ∉ K := by
  by_contra! h
  obtain ⟨ε, hε, hεK⟩ := exists_pos_forall_Ioo_subset_maximalMIntegralCurveDomain hv hK
  set J := maximalMIntegralCurveDomain v p
  set b := sSup J
  have hJb : ∀ t ∈ J, t ≤ b := fun t ht ↦ le_csSup hbdd ht
  -- `t₀ < b`, since `J` is open
  obtain ⟨η, hη, hηJ⟩ := Metric.isOpen_iff.mp (isOpen_maximalMIntegralCurveDomain v p) t₀ ht₀
  have ht₀b : t₀ < b := lt_of_lt_of_le (by linarith : t₀ < t₀ + η / 2)
    (hJb _ (hηJ (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)))
  obtain ⟨t, htJ, ht⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀⟩
    (show max t₀ (b - ε / 2) < b from max_lt ht₀b (by linarith))
  have hK' := h t htJ ((le_max_left _ _).trans ht.le)
  have hshift : ε / 2 + t ∈ J := by
    have hmem := hεK _ hK' (show ε / 2 ∈ Ioo (-ε) ε from ⟨by linarith, by linarith⟩)
    rw [maximalMIntegralCurveDomain_maximalMIntegralCurve hv htJ] at hmem
    exact hmem
  linarith [hJb _ hshift, (le_max_right t₀ (b - ε / 2)).trans_lt ht]

/-- **Escape lemma, backward in time.** Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold
without boundary modelled on a real Banach space. If `maximalMIntegralCurveDomain v p` is bounded
below, then for every compact `K ⊆ M` and every `t₀` in that domain, the maximal integral curve
through `p` is outside `K` at some time `t ≤ t₀` of the domain. This is Lee, Lemma 9.19 (backward
in time). -/
theorem exists_le_maximalMIntegralCurve_notMem_of_bddBelow
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {p : M} {K : Set M}
    (hK : IsCompact K) (hbdd : BddBelow (maximalMIntegralCurveDomain v p)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ maximalMIntegralCurveDomain v p) :
    ∃ t ∈ maximalMIntegralCurveDomain v p, t ≤ t₀ ∧ maximalMIntegralCurve v p t ∉ K := by
  by_contra! h
  obtain ⟨ε, hε, hεK⟩ := exists_pos_forall_Ioo_subset_maximalMIntegralCurveDomain hv hK
  set J := maximalMIntegralCurveDomain v p
  set b := sInf J
  have hJb : ∀ t ∈ J, b ≤ t := fun t ht ↦ csInf_le hbdd ht
  obtain ⟨η, hη, hηJ⟩ := Metric.isOpen_iff.mp (isOpen_maximalMIntegralCurveDomain v p) t₀ ht₀
  have ht₀b : b < t₀ := lt_of_le_of_lt
    (hJb _ (hηJ (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)))
    (by linarith : t₀ - η / 2 < t₀)
  obtain ⟨t, htJ, ht⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀⟩
    (show b < min t₀ (b + ε / 2) from lt_min ht₀b (by linarith))
  have hK' := h t htJ (ht.le.trans (min_le_left _ _))
  have hshift : -(ε / 2) + t ∈ J := by
    have hmem := hεK _ hK' (show -(ε / 2) ∈ Ioo (-ε) ε from ⟨by linarith, by linarith⟩)
    rw [maximalMIntegralCurveDomain_maximalMIntegralCurve hv htJ] at hmem
    exact hmem
  linarith [hJb _ hshift, ht.trans_le (min_le_right t₀ (b + ε / 2))]

/-- **Compactly supported vector fields are complete.** Let `v` be a `C¹` vector field with compact
support on a Hausdorff `C¹` manifold without boundary modelled on a real Banach space. Then every
maximal integral curve of `v` is defined on all of `ℝ`. This is Lee, Theorem 9.16. -/
theorem maximalMIntegralCurveDomain_eq_univ_of_hasCompactSupport
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : HasCompactSupport (fun x ↦ (v x : E))) (p : M) :
    maximalMIntegralCurveDomain v p = univ := by
  obtain ⟨ε, hε, hεK⟩ := exists_pos_forall_Ioo_subset_maximalMIntegralCurveDomain hv hsupp
  have hlocal : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε) := by
    intro x
    by_cases hx : x ∈ tsupport (fun x ↦ (v x : E))
    · exact ⟨maximalMIntegralCurve v x, maximalMIntegralCurve_zero v x,
        (isMIntegralCurveOn_maximalMIntegralCurve hv x).mono (hεK x hx)⟩
    · exact ⟨fun _ ↦ x, rfl,
        (isMIntegralCurve_const (image_eq_zero_of_notMem_tsupport hx)).isMIntegralCurveOn _⟩
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε hlocal p
  exact eq_univ_of_univ_subset (subset_maximalMIntegralCurveDomain isOpen_univ
    ordConnected_univ (mem_univ 0) hγ0 (hγ.isMIntegralCurveOn univ))

/-- **Vector fields on compact manifolds are complete.** Let `v` be a `C¹` vector field on a
compact Hausdorff `C¹` manifold without boundary modelled on a real Banach space. Then every
maximal integral curve of `v` is defined on all of `ℝ`, and
`maximalMFlowDomain v = univ`. This is Lee, Corollary 9.17. -/
theorem maximalMFlowDomain_eq_univ_of_compactSpace [CompactSpace M]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) : maximalMFlowDomain v = univ :=
  eq_univ_of_forall fun q ↦ by
    simp [mem_maximalMFlowDomain, maximalMIntegralCurveDomain_eq_univ_of_hasCompactSupport hv
      (HasCompactSupport.of_compactSpace _) q.2]

end
