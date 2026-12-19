/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.GeodesicFlow
public import MathlibExt.Geometry.Manifold.Lorentzian.CausalTopology

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Whitehead convex neighborhoods, Lorentzian Gauss Lemma, and local causal push-up

For a Hausdorff, boundaryless smooth spacetime `S : Lorentzian.Spacetime I M`, this file constructs
Whitehead normal convex neighborhoods around every point `q : M`, proves the Lorentzian Gauss
Lemma for the local exponential map, characterizes the local chronological and causal futures via
the quadratic form `Q_x(y) = g_x(log_x y, log_x y)`, and proves local push-up, corner push-up, and
the local linear time lower bound used by the Limit Curve Theorem.

## Main definitions and results

* `Lorentzian.Spacetime.WhiteheadNbhd`: a normal convex neighborhood `U` around `q` in the chart
  `extChartAt I q`, equipped with its smooth chart flow `Φ`, smooth inverse `log`, and uniform
  linear time functional `ℓ`.
* `Lorentzian.Spacetime.WhiteheadNbhd.exists_whiteheadNbhd`: existence of a `WhiteheadNbhd` at
  every `q : M`.
* `Lorentzian.Spacetime.WhiteheadNbhd.gauss_lemma`: the Lorentzian Gauss Lemma
  `G(exp_x v)(D_v(exp_x)(v) w, γ'(1)) = G(x)(w, v)`.
* `Lorentzian.Spacetime.WhiteheadNbhd.hasFDerivAt_quad`: `D_y Q_x(y) w = 2 G(y)(γ'(1), w)`.
* `Lorentzian.Spacetime.WhiteheadNbhd.chronologicallyPrecedes_of_log_futureTimelike`,
  `Lorentzian.Spacetime.WhiteheadNbhd.log_futureTimelike_of_timelikeCurveOn`: exact local
  characterization of `I⁺_U`.
* `Lorentzian.Spacetime.WhiteheadNbhd.pushUp_timelike_causal`: local push-up in `U`.
* `Lorentzian.Spacetime.WhiteheadNbhd.corner_pushUp`: if two future null geodesic segments meet at
  a corner with non-proportional velocities, points slightly before and after the corner are
  chronologically related.
-/

@[expose] public section

open Bundle Set Filter Topology ContinuousLinearMap Metric
open scoped Manifold ContDiff

noncomputable section

namespace Lorentzian

namespace Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### Auxiliary Euclidean inner product on the finite-dimensional model space `E` -/

/-- A smooth Euclidean inner product on `E` induced by `Module.finBasis ℝ E`. -/
def eucInner (u v : E) : ℝ :=
  ∑ i, (Module.finBasis ℝ E).repr u i * (Module.finBasis ℝ E).repr v i

/-- The Euclidean norm squared `eucInner u u` on `E`. -/
def eucNormSq (u : E) : ℝ := eucInner u u

lemma eucInner_symm (u v : E) : eucInner u v = eucInner v u := by
  simp only [eucInner]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma eucInner_add_left (u₁ u₂ v : E) :
    eucInner (u₁ + u₂) v = eucInner u₁ v + eucInner u₂ v := by
  simp only [eucInner, map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma eucInner_smul_left (c : ℝ) (u v : E) :
    eucInner (c • u) v = c * eucInner u v := by
  simp only [eucInner, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

lemma eucNormSq_nonneg (u : E) : 0 ≤ eucNormSq u := by
  unfold eucNormSq eucInner
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

lemma eucNormSq_eq_zero_iff (u : E) : eucNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        (Module.finBasis ℝ E).repr u i * (Module.finBasis ℝ E).repr u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).mp h
    rw [← (Module.finBasis ℝ E).sum_repr u]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : (Module.finBasis ℝ E).repr u i = 0 := mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))
    rw [hi, zero_smul]
  · rintro rfl; simp [eucNormSq, eucInner]

/-- Continuity of `eucNormSq`. -/
lemma continuous_eucNormSq : Continuous (eucNormSq : E → ℝ) := by
  let bas := Module.finBasis ℝ E
  change Continuous fun u : E ↦ ∑ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
    bas.repr u i * bas.repr u i
  have hgen : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      Continuous (fun u : E ↦ ∑ i ∈ s, bas.repr u i * bas.repr u i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      have hc : Continuous (fun u : E ↦ bas.repr u i) :=
        (LinearMap.toContinuousLinearMap (bas.coord i)).continuous
      have h1 : Continuous (fun u : E ↦ bas.repr u i * bas.repr u i +
          ∑ j ∈ s, bas.repr u j * bas.repr u j) := (hc.mul hc).add ih
      simpa [Finset.sum_insert hi] using h1
  exact hgen Finset.univ

/-- Equivalence of `eucNormSq` and `‖·‖²` on finite-dimensional `E`. -/
lemma exists_eucNormSq_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ u : E, c₁ * ‖u‖ ^ 2 ≤ eucNormSq u ∧ eucNormSq u ≤ c₂ * ‖u‖ ^ 2 := by
  have hcont : Continuous (eucNormSq : E → ℝ) := continuous_eucNormSq
  by_cases htriv : Subsingleton E
  · refine ⟨1, 1, one_pos, one_pos, fun u ↦ ?_⟩
    have hu : u = 0 := Subsingleton.elim u 0
    subst hu; simp [eucNormSq, eucInner]
  · rw [not_subsingleton_iff_nontrivial] at htriv
    have hcomp : IsCompact (sphere (0 : E) 1) := isCompact_sphere 0 1
    have hne : (sphere (0 : E) 1).Nonempty := by
      obtain ⟨u, hu⟩ := exists_ne (0 : E)
      exact ⟨‖u‖⁻¹ • u, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩
    obtain ⟨u_min, hu_min, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    obtain ⟨u_max, hu_max, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    have hc1 : 0 < eucNormSq u_min := by
      refine lt_of_le_of_ne (eucNormSq_nonneg u_min) (Ne.symm ?_)
      intro h0
      have h1 := (eucNormSq_eq_zero_iff u_min).mp h0
      rw [mem_sphere_zero_iff_norm, h1, norm_zero] at hu_min
      norm_num at hu_min
    have hc2 : 0 < eucNormSq u_max := hc1.trans_le (hmax hu_min)
    refine ⟨eucNormSq u_min, eucNormSq u_max, hc1, hc2, fun u ↦ ?_⟩
    by_cases hu : u = 0
    · subst hu; simp [eucNormSq, eucInner]
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      set w : E := ‖u‖⁻¹ • u
      have hw : w ∈ sphere (0 : E) 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hnu.ne']
      have hsc : eucNormSq u = ‖u‖ ^ 2 * eucNormSq w := by
        have h1 : u = ‖u‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hnu.ne']
        conv_lhs => rw [h1]
        change eucInner (‖u‖ • w) (‖u‖ • w) = _
        rw [eucInner_smul_left, eucInner_symm w (‖u‖ • w), eucInner_smul_left]
        change ‖u‖ * (‖u‖ * eucNormSq w) = ‖u‖ ^ 2 * eucNormSq w
        ring
      rw [hsc]
      constructor
      · have hle : eucNormSq u_min ≤ eucNormSq w := hmin hw
        nlinarith [sq_nonneg ‖u‖]
      · have hle : eucNormSq w ≤ eucNormSq u_max := hmax hw
        nlinarith [sq_nonneg ‖u‖]

lemma eucInner_hasDerivAt {u v u' v' : ℝ → E} {t : ℝ}
    (hu : HasDerivAt u (u' t) t) (hv : HasDerivAt v (v' t) t) :
    HasDerivAt (fun r ↦ eucInner (u r) (v r))
      (eucInner (u' t) (v t) + eucInner (u t) (v' t)) t := by
  let bas := Module.finBasis ℝ E
  have hterm (i) : HasDerivAt (fun r ↦ bas.repr (u r) i * bas.repr (v r) i)
      (bas.repr (u' t) i * bas.repr (v t) i + bas.repr (u t) i * bas.repr (v' t) i) t :=
    ((LinearMap.toContinuousLinearMap (bas.coord i)).hasFDerivAt.comp_hasDerivAt t hu).mul
      ((LinearMap.toContinuousLinearMap (bas.coord i)).hasFDerivAt.comp_hasDerivAt t hv)
  have hsum : HasDerivAt (fun r ↦ ∑ i, bas.repr (u r) i * bas.repr (v r) i)
      (∑ i, (bas.repr (u' t) i * bas.repr (v t) i + bas.repr (u t) i * bas.repr (v' t) i)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  change HasDerivAt (fun r ↦ ∑ i, bas.repr (u r) i * bas.repr (v r) i) _ t
  refine hsum.congr_deriv ?_
  simp only [eucInner, Finset.sum_add_distrib]
  rfl

/-- Cauchy-Schwarz for `eucInner`: `(eucInner u v)^2 ≤ eucNormSq u * eucNormSq v`. -/
lemma sq_eucInner_le (u v : E) : (eucInner u v) ^ 2 ≤ eucNormSq u * eucNormSq v := by
  simpa [eucInner, eucNormSq, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ (Module.finBasis ℝ E).repr u i) (fun i ↦ (Module.finBasis ℝ E).repr v i)

/-- Basis expansion of `S.metricInCoord q z u v`. -/
private lemma metricInCoord_eq_sum_basis (S : Spacetime I M) (q : M) (z u v : E) :
    S.metricInCoord q z u v =
      ∑ i, ∑ j, ((Module.finBasis ℝ E).repr u i * (Module.finBasis ℝ E).repr v j) *
        S.metricInCoord q z (Module.finBasis ℝ E i) (Module.finBasis ℝ E j) := by
  let bas := Module.finBasis ℝ E
  conv_lhs => rw [← bas.sum_repr u, ← bas.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Linear time functional lower bound on future causal vectors in a chart -/

/-- **Local linear time lower bound on future causal vectors.**
At every `q : M`, there exist a ball `ball (φ q) r ⊆ (extChartAt I q).target`, a continuous linear
functional `ℓ : E →L[ℝ] ℝ`, and a constant `c > 0` such that at every `x ∈ ball (φ q) r`, every
nonzero vector `v ∈ E` that is future causal at `φ.symm x` (`G(x)(v, v) ≤ 0` and
`G(x)(v, T_x) < 0`) satisfies `c * ‖v‖ ≤ ℓ v`. -/
theorem exists_linear_time_lower_bound (S : Spacetime I M) [I.Boundaryless] (q : M) :
    ∃ (r c : ℝ) (ℓ : E →L[ℝ] ℝ),
      0 < r ∧ 0 < c ∧ ball (extChartAt I q q) r ⊆ (extChartAt I q).target ∧
      ∀ x ∈ ball (extChartAt I q q) r, ∀ v : E,
        S.metricInCoord q x v v ≤ 0 →
        S.metricInCoord q x v
          ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ
            ((extChartAt I q).symm x) (S.timeOrientation ((extChartAt I q).symm x))) ≤ 0 →
        c * ‖v‖ ≤ ℓ v := by
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  set Tq : E := e.continuousLinearMapAt ℝ q (S.timeOrientation q)
  set ℓ : E →L[ℝ] ℝ := -S.metricInCoord q (φ q) Tq
  have hT_coord (x : E) (hx : x ∈ φ.target) :
      e.symmL ℝ (φ.symm x) (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) =
        S.timeOrientation (φ.symm x) := by
    have hsrc : φ.symm x ∈ (chartAt H q).source := by
      simpa [φ, extChartAt_source] using φ.map_target hx
    have hbase : φ.symm x ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc
    rw [Trivialization.symmL_apply e hbase, e.continuousLinearMapAt_apply_of_mem ℝ hbase]
    exact e.symm_apply_apply_mk hbase (S.timeOrientation (φ.symm x))
  have hTq_symm : e.symmL ℝ q Tq = S.timeOrientation q := by
    have := hT_coord (φ q) (mem_extChartAt_target q)
    rwa [extChartAt_to_inv q] at this
  have hTq_tl : S.metricInCoord q (φ q) Tq Tq < 0 := by
    rw [S.metricInCoord_apply, extChartAt_to_inv q, hTq_symm]
    exact S.timeOrientation_timelike q
  -- First prove at `φ q`: for every `v ∈ sphere 0 1` with `G(φ q)(v, v) ≤ 0` and `G(φ q)(v, Tq) ≤
  -- 0`,
  -- we have `ℓ v > 0`.
  have hpos_at_q : ∀ v : E, ‖v‖ = 1 → S.metricInCoord q (φ q) v v ≤ 0 →
      S.metricInCoord q (φ q) v Tq ≤ 0 → 0 < ℓ v := by
    intro v hv1 hvv hvT
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv1; norm_num at hv1
    have hsym_ne : e.symmL ℝ q v ≠ 0 := by
      intro h0
      have hqbase : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
      have h1 := congrArg (e.continuousLinearMapAt ℝ q) h0
      rw [map_zero, Trivialization.symmL_apply e hqbase,
        e.continuousLinearMapAt_apply_of_mem ℝ hqbase, e.apply_mk_symm hqbase] at h1
      exact hv_ne h1
    by_contra hle
    push Not at hle
    have h0 : S.metricInCoord q (φ q) Tq v = 0 := by
      have h1 : 0 ≤ S.metricInCoord q (φ q) Tq v := by simpa [ℓ] using hle
      have h2 : S.metricInCoord q (φ q) Tq v = S.metricInCoord q (φ q) v Tq :=
        S.metricInCoord_symm q (φ q) Tq v
      linarith
    have horth : S.g q (S.timeOrientation q) (e.symmL ℝ q v) = 0 := by
      rw [S.metricInCoord_apply, extChartAt_to_inv q, hTq_symm] at h0
      exact h0
    have hpos := S.posDef_orthogonal_of_timelike (S.timeOrientation_timelike q) horth hsym_ne
    have hvv' : S.g q (e.symmL ℝ q v) (e.symmL ℝ q v) ≤ 0 := by
      rw [S.metricInCoord_apply, extChartAt_to_inv q] at hvv
      exact hvv
    linarith
  -- Find `r > 0` and `c > 0` by compactness of the unit sphere `sphere (0 : E) 1`.
  have hopen_tgt : IsOpen φ.target := isOpen_extChartAt_target q
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hopen_tgt (φ q) (mem_extChartAt_target q)
  -- Continuity of `(x, v) ↦ G(x)(v, v)` and `(x, v) ↦ G(x)(v, T_x)` on `φ.target ×ˢ univ`.
  let Tfn : E → E := fun x ↦ e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))
  have hTfn_cont : ContinuousOn Tfn φ.target := by
    intro x hx
    have hsymm_c : ContinuousAt φ.symm x :=
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) q).contMDiffAt
        (hopen_tgt.mem_nhds hx)).continuousAt
    have hxsrc : φ.symm x ∈ (chartAt H q).source := by
      simpa [φ, extChartAt_source] using φ.map_target hx
    have hxbase : φ.symm x ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hxsrc
    have hsec_c : ContinuousAt (fun y ↦ (e ⟨y, S.timeOrientation y⟩).2) (φ.symm x) :=
      ((e.contMDiffAt_section_iff hxbase).mp (S.timeOrientation_contMDiff (φ.symm x))).continuousAt
    have hcomp := hsec_c.comp hsymm_c
    refine (hcomp.congr ?_).continuousWithinAt
    filter_upwards [hopen_tgt.mem_nhds hx] with y hy
    have hybase : φ.symm y ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using φ.map_target hy
    exact (e.continuousLinearMapAt_apply_of_mem ℝ hybase _).symm
  have hG_cont : ContinuousOn (fun p : E × E ↦ S.metricInCoord q p.1 p.2 p.2) (φ.target ×ˢ univ) :=
    by
    intro p hp
    have hM : ContDiffAt ℝ ∞ (fun z : E × E ↦ S.metricInCoord q z.1) p :=
      ((S.contDiffOn_metricInCoord q).contDiffAt (hopen_tgt.mem_nhds hp.1)).comp p contDiffAt_fst
    exact ((hM.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).continuousAt.continuousWithinAt
  have hGT_cont : ContinuousOn (fun p : E × E ↦ S.metricInCoord q p.1 p.2 (Tfn p.1))
      (φ.target ×ˢ univ) := by
    intro p hp
    have hM : ContinuousAt (fun z : E × E ↦ S.metricInCoord q z.1) p :=
      (((S.contDiffOn_metricInCoord q).contDiffAt (hopen_tgt.mem_nhds hp.1)).comp p
        contDiffAt_fst).continuousAt
    have hT : ContinuousAt (fun z : E × E ↦ Tfn z.1) p :=
      (hTfn_cont.continuousAt (hopen_tgt.mem_nhds hp.1)).comp continuousAt_fst
    exact ((hM.clm_apply continuousAt_snd).clm_apply hT).continuousWithinAt
  -- For every `v ∈ sphere 0 1`, either `ℓ v > 0`, or `G(φ q)(v, v) > 0`, or `G(φ q)(v, Tq) > 0`.
  -- Hence the open set `O := {p | 0 < ℓ p.2 ∨ 0 < G(p.1)(p.2, p.2) ∨ 0 < G(p.1)(p.2, Tfn p.1)}`
  -- covers `{φ q} ×ˢ sphere 0 1`.
  -- Better: find a positive lower bound `c > 0` on the compact set
  -- `S₀ := {v ∈ sphere 0 1 | G(φ q)(v, v) ≤ 0 ∧ G(φ q)(v, Tq) ≤ 0}` first, then use
  -- `generalized_tube_lemma`.
  let S₀ : Set E := {v ∈ sphere (0 : E) 1 |
    S.metricInCoord q (φ q) v v ≤ 0 ∧ S.metricInCoord q (φ q) v Tq ≤ 0}
  have hS₀_closed : IsClosed S₀ := by
    have h1 : IsClosed {v : E | S.metricInCoord q (φ q) v v ≤ 0} :=
      isClosed_le ((S.metricInCoord q (φ q)).continuous.clm_apply continuous_id) continuous_const
    have h2 : IsClosed {v : E | S.metricInCoord q (φ q) v Tq ≤ 0} :=
      isClosed_le ((S.metricInCoord q (φ q)).continuous.clm_apply continuous_const) continuous_const
    exact isClosed_sphere.inter (h1.inter h2)
  have hS₀_comp : IsCompact S₀ := (isCompact_sphere (0 : E) 1).of_isClosed_subset hS₀_closed
    (fun _ hv ↦ hv.1)
  -- `c₀ := min on S₀ of ℓ` (or `1` if `S₀` is empty; note `Tq / ‖Tq‖ ∈ S₀` so `S₀` is nonempty).
  have hTq_ne : Tq ≠ 0 := by
    intro h0; rw [h0] at hTq_tl; simp only [map_zero] at hTq_tl; exact lt_irrefl 0 hTq_tl
  have hS₀_ne : S₀.Nonempty := by
    refine ⟨‖Tq‖⁻¹ • Tq, ?_, ?_, ?_⟩
    · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTq_ne)]
    · simp only [map_smul, smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hTq_tl.le)
    · simp only [map_smul, smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hTq_tl.le
  obtain ⟨v₀, hv₀S, hv₀min⟩ := hS₀_comp.exists_isMinOn hS₀_ne ℓ.continuous.continuousOn
  set c₀ : ℝ := ℓ v₀
  have hc₀ : 0 < c₀ := hpos_at_q v₀ (mem_sphere_zero_iff_norm.mp hv₀S.1) hv₀S.2.1 hv₀S.2.2
  -- Now consider the open subset of `φ.target ×ˢ E`:
  -- `O := {(x, v) ∈ φ.target ×ˢ univ | c₀ / 2 < ℓ v ∨ 0 < G(x)(v, v) ∨ 0 < G(x)(v, Tfn x)}`.
  let O : Set (E × E) := (φ.target ×ˢ univ) ∩
    ({p : E × E | c₀ / 2 < ℓ p.2} ∪ {p : E × E | 0 < S.metricInCoord q p.1 p.2 p.2} ∪
      {p : E × E | 0 < S.metricInCoord q p.1 p.2 (Tfn p.1)})
  have hO_open : IsOpen O := by
    have h1 : IsOpen ((φ.target ×ˢ (univ : Set E)) ∩ {p : E × E | c₀ / 2 < ℓ p.2}) :=
      (hopen_tgt.prod isOpen_univ).inter
        (isOpen_lt continuous_const (ℓ.continuous.comp continuous_snd))
    have h2 : IsOpen ((φ.target ×ˢ (univ : Set E)) ∩
        {p : E × E | 0 < S.metricInCoord q p.1 p.2 p.2}) :=
      hG_cont.isOpen_inter_preimage (hopen_tgt.prod isOpen_univ) isOpen_Ioi
    have h3 : IsOpen ((φ.target ×ˢ (univ : Set E)) ∩
        {p : E × E | 0 < S.metricInCoord q p.1 p.2 (Tfn p.1)}) :=
      hGT_cont.isOpen_inter_preimage (hopen_tgt.prod isOpen_univ) isOpen_Ioi
    convert (h1.union h2).union h3 using 1
    ext p; simp only [O, mem_inter_iff, mem_union, mem_ofPred_eq]; tauto
  have hO_cov : ({φ q} : Set E) ×ˢ sphere (0 : E) 1 ⊆ O := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    have hx' : x = φ q := mem_singleton_iff.mp hx
    subst hx'
    refine ⟨⟨mem_extChartAt_target q, mem_univ _⟩, ?_⟩
    by_cases h1 : S.metricInCoord q (φ q) v v ≤ 0
    · by_cases h2 : S.metricInCoord q (φ q) v Tq ≤ 0
      · left; left
        have hle : c₀ ≤ ℓ v := hv₀min ⟨hv, h1, h2⟩
        change c₀ / 2 < ℓ v
        linarith
      · right
        have hTq_eq : Tfn (φ q) = Tq := by dsimp only [Tfn, Tq]; rw [extChartAt_to_inv q]
        change 0 < S.metricInCoord q (φ q) v (Tfn (φ q))
        rw [hTq_eq]
        exact not_le.mp h2
    · left; right; exact not_le.mp h1
  obtain ⟨U_x, U_v, hUx_open, _, hqUx, hsph_sub, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : E) 1) hO_open hO_cov
  obtain ⟨r', hr', hr'sub⟩ := Metric.isOpen_iff.mp hUx_open (φ q) (hqUx (mem_singleton _))
  set r := min r' R
  have hr : 0 < r := lt_min hr' hR
  refine ⟨r, c₀ / 2, ℓ, hr, half_pos hc₀, (ball_subset_ball (min_le_right _ _)).trans hRsub,
    fun x hx v hvv hvT ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w : E := ‖v‖⁻¹ • v
    have hw : w ∈ sphere (0 : E) 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hnv.ne']
    have hmem : (x, w) ∈ O :=
      hprod_sub ⟨hr'sub (ball_subset_ball (min_le_left _ _) hx), hsph_sub hw⟩
    have hww : S.metricInCoord q x w w ≤ 0 := by
      simp only [w, map_smul, smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnv.le)
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnv.le) hvv)
    have hwT : S.metricInCoord q x w (Tfn x) ≤ 0 := by
      simp only [w, map_smul, smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnv.le) hvT
    rcases hmem.2 with (hℓ | hpos1) | hpos2
    · have h1 : c₀ / 2 < ‖v‖⁻¹ * ℓ v := by simpa [w, map_smul, smul_eq_mul] using hℓ
      have h2 := (lt_inv_mul_iff₀ hnv).mp h1
      linarith
    · exact absurd hpos1 (not_lt.mpr hww)
    · exact absurd hpos2 (not_lt.mpr hwT)

/-! ### Whitehead normal convex neighborhoods -/

/-- A **Whitehead normal convex neighborhood** around `q : M` in the chart `φ = extChartAt I q`:
an open Euclidean ball `U_E = {x | eucNormSq (x - φ q) < ρ²}` (mapping via `φ.symm` to an open
neighborhood `U` of `q`) on which the chart geodesic flow `Φ` and its inverse `log` are `C^∞`,
every pair `(x, y) ∈ U_E × U_E` has a unique radial velocity `v = log x y ∈ ball 0 δVel` whose
chart geodesic stays in `U_E` on `[0, 1]` and ends at `y`, and a uniform linear time functional `ℓ`
bounds `cTime * ‖v‖ ≤ ℓ v` on future causal vectors. -/
structure WhiteheadNbhd (S : Spacetime I M) (q : M) where
  rBall : ℝ
  hrBall : 0 < rBall
  δVel : ℝ
  hδVel : 0 < δVel
  ρ : ℝ
  hρ : 0 < ρ
  Φ : ℝ → E × E → E × E
  log : E → E → E
  ℓ : E →L[ℝ] ℝ
  cTime : ℝ
  hcTime : 0 < cTime
  rBall_subset : ball (extChartAt I q q) rBall ⊆ (extChartAt I q).target
  eucBall_subset : {x : E | eucNormSq (x - extChartAt I q q) <
    ρ ^ 2} ⊆ ball (extChartAt I q q) rBall
  Φ_contDiff : ContDiffOn ℝ ∞ (fun p : ℝ × E × E ↦ Φ p.1 p.2)
    (Ioo (-2) 2 ×ˢ (ball (extChartAt I q q) rBall ×ˢ ball (0 : E) δVel))
  Φ_zero : ∀ z ∈ ball (extChartAt I q q) rBall ×ˢ ball (0 : E) δVel, Φ 0 z = z
  Φ_ode : ∀ t ∈ Ioo (-2) 2, ∀ z ∈ ball (extChartAt I q q) rBall ×ˢ ball (0 : E) δVel,
    (Φ t z).1 ∈ (extChartAt I q).target ∧
    HasDerivAt (fun s ↦ Φ s z) ((Φ t z).2, -S.christoffel q (Φ t z).1 (Φ t z).2 (Φ t z).2) t
  Φ_scale : ∀ x ∈ ball (extChartAt I q q) rBall, ∀ v ∈ ball (0 : E) δVel,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (Φ t (x, s • v)).1 = (Φ (s * t) (x, v)).1 ∧
      (Φ t (x, s • v)).2 = s • (Φ (s * t) (x, v)).2
  log_contDiff : ContDiffOn ℝ ∞ (fun p : E × E ↦ log p.1 p.2)
    ({x : E | eucNormSq (x - extChartAt I q q) < ρ ^ 2} ×ˢ
      {x : E | eucNormSq (x - extChartAt I q q) < ρ ^ 2})
  log_mem_ball : ∀ x y, eucNormSq (x - extChartAt I q q) < ρ ^ 2 →
    eucNormSq (y - extChartAt I q q) < ρ ^ 2 → log x y ∈ ball (0 : E) δVel
  exp_log : ∀ x y, eucNormSq (x - extChartAt I q q) < ρ ^ 2 →
    eucNormSq (y - extChartAt I q q) < ρ ^ 2 → (Φ 1 (x, log x y)).1 = y
  log_exp : ∀ x v, eucNormSq (x - extChartAt I q q) < ρ ^ 2 →
    v ∈ ball (0 : E) δVel → eucNormSq ((Φ 1 (x, v)).1 - extChartAt I q q) < ρ ^ 2 →
    log x (Φ 1 (x, v)).1 = v
  convex_geo : ∀ x y, eucNormSq (x - extChartAt I q q) < ρ ^ 2 →
    eucNormSq (y - extChartAt I q q) < ρ ^ 2 → ∀ t ∈ Icc (0 : ℝ) 1,
      eucNormSq ((Φ t (x, log x y)).1 - extChartAt I q q) < ρ ^ 2
  time_lower : ∀ x, eucNormSq (x - extChartAt I q q) < ρ ^ 2 → ∀ v : E,
    S.metricInCoord q x v v ≤ 0 →
    S.metricInCoord q x v
      ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ
        ((extChartAt I q).symm x) (S.timeOrientation ((extChartAt I q).symm x))) ≤ 0 →
    cTime * ‖v‖ ≤ ℓ v

namespace WhiteheadNbhd

variable {S : Spacetime I M} {q : M} (W : S.WhiteheadNbhd q)

/-- The Euclidean coordinate ball `U_E ⊆ E` of the Whitehead neighborhood `W`. -/
def coordSet : Set E := {x : E | eucNormSq (x - extChartAt I q q) < W.ρ ^ 2}

/-- The open neighborhood `U = (extChartAt I q).symm '' U_E ⊆ M` around `q`. -/
def set : Set M := (extChartAt I q).symm '' W.coordSet

lemma isOpen_coordSet : IsOpen W.coordSet :=
  isOpen_lt (continuous_eucNormSq.comp (continuous_id.sub continuous_const)) continuous_const

lemma center_mem_coordSet : extChartAt I q q ∈ W.coordSet := by
  simp only [coordSet, mem_ofPred_eq, sub_self, eucNormSq, eucInner, map_zero, Finsupp.coe_zero,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  exact sq_pos_of_pos W.hρ

lemma coordSet_subset_target : W.coordSet ⊆ (extChartAt I q).target :=
  W.eucBall_subset.trans W.rBall_subset

lemma mem_set_iff [I.Boundaryless] {p : M} :
    p ∈ W.set ↔ p ∈ (chartAt H q).source ∧ extChartAt I q p ∈ W.coordSet := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxt : x ∈ (extChartAt I q).target := W.coordSet_subset_target hx
    refine ⟨by simpa [extChartAt_source] using (extChartAt I q).map_target hxt, ?_⟩
    rwa [(extChartAt I q).right_inv hxt]
  · rintro ⟨hsrc, hx⟩
    exact ⟨extChartAt I q p, hx,
      (extChartAt I q).left_inv (by simpa [extChartAt_source] using hsrc)⟩

lemma isOpen_set [I.Boundaryless] : IsOpen W.set := by
  have hEq : W.set = (chartAt H q).source ∩ (extChartAt I q) ⁻¹' W.coordSet := by
    ext p; exact W.mem_set_iff
  rw [hEq]
  have hcont : ContinuousOn (extChartAt I q) (chartAt H q).source := by
    intro p hp
    exact (continuousAt_extChartAt' (I :=
      I) (by simpa [extChartAt_source] using hp)).continuousWithinAt
  exact hcont.isOpen_inter_preimage (chartAt H q).open_source W.isOpen_coordSet

lemma center_mem_set [I.Boundaryless] : q ∈ W.set :=
  W.mem_set_iff.mpr ⟨mem_chart_source H q, W.center_mem_coordSet⟩

/-- The chart exponential map `v ↦ (Φ 1 (x, v)).1` at `x ∈ W.coordSet`. -/
def chartExp (x v : E) : E := (W.Φ 1 (x, v)).1

/-- The radial geodesic velocity curve on `M` from `φ.symm x` to `φ.symm y` for `x,
  y ∈ W.coordSet`. -/
def radialGeoVel (x y : E) (t : ℝ) : TangentBundle I M :=
  ⟨(extChartAt I q).symm (W.Φ t (x, W.log x y)).1,
    (trivializationAt E (TangentSpace I) q).symmL ℝ
      ((extChartAt I q).symm (W.Φ t (x, W.log x y)).1) (W.Φ t (x, W.log x y)).2⟩

lemma isGeodesicVelocityCurveOn_radialGeoVel [I.Boundaryless] {x y : E}
    (hx : x ∈ W.coordSet) (hy : y ∈ W.coordSet) :
    S.IsGeodesicVelocityCurveOn (W.radialGeoVel x y) (Icc 0 1) := by
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  have hz : (x, W.log x y) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel :=
    ⟨W.eucBall_subset hx, W.log_mem_ball x y hx hy⟩
  have hsrc : ∀ t ∈ Icc (0 : ℝ) 1, (W.radialGeoVel x y t).proj ∈ (chartAt H q).source := by
    intro t ht
    have h1 := (W.Φ_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ hz).1
    simpa [radialGeoVel, φ, extChartAt_source] using φ.map_target h1
  rw [S.isGeodesicVelocityCurveOn_iff_coord (uniqueDiffOn_Icc zero_lt_one) hsrc]
  have hα_eq : ∀ t ∈ Icc (0 : ℝ) 1, φ (W.radialGeoVel x y t).proj = (W.Φ t (x, W.log x y)).1 :=
    fun t ht ↦ φ.right_inv (W.Φ_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ hz).1
  have hv_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      e.continuousLinearMapAt ℝ (W.radialGeoVel x y t).proj (W.radialGeoVel x y t).snd =
        (W.Φ t (x, W.log x y)).2 := fun t ht ↦ by
    have hbase : (W.radialGeoVel x y t).proj ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc t ht
    dsimp only [radialGeoVel, e] at hbase ⊢
    rw [Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) q) hbase]
    change (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ
        ((extChartAt I q).symm (W.Φ t (x, W.log x y)).1)
        ((trivializationAt E (TangentSpace I) q).symm
          ((extChartAt I q).symm (W.Φ t (x, W.log x y)).1) (W.Φ t (x, W.log x y)).2) = _
    rw [(trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem ℝ hbase,
      (trivializationAt E (TangentSpace I) q).apply_mk_symm hbase]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t
      (W.Φ_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ hz).2).hasDerivWithinAt (s := Icc 0 1)
    exact (h1.congr (fun s hs ↦ hα_eq s hs) (hα_eq t ht)).congr_deriv (hv_eq t ht).symm
  · have h1 := ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t
      (W.Φ_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ hz).2).hasDerivWithinAt (s := Icc 0 1)
    refine (h1.congr (fun s hs ↦ hv_eq s hs) (hv_eq t ht)).congr_deriv ?_
    change -S.christoffel q (W.Φ t (x, W.log x y)).1 (W.Φ t (x, W.log x y)).2
        (W.Φ t (x, W.log x y)).2 =
      -S.christoffel q (φ (W.radialGeoVel x y t).proj)
        (e.continuousLinearMapAt ℝ (W.radialGeoVel x y t).proj (W.radialGeoVel x y t).snd)
        (e.continuousLinearMapAt ℝ (W.radialGeoVel x y t).proj (W.radialGeoVel x y t).snd)
    rw [hα_eq t ht, hv_eq t ht]

/-- **Lorentzian Gauss Lemma in a Whitehead neighborhood.**
For `x ∈ W.coordSet`, `v ∈ ball 0 W.δVel`, and `w : E`,
`G(exp_x v)(D_v(exp_x)(v) w, (Φ 1 (x, v)).2) = G(x)(w, v)`. -/
theorem gauss_lemma [T2Space M] [I.Boundaryless] {x v : E}
    (hx : x ∈ W.coordSet) (hv : v ∈ ball (0 : E) W.δVel) (w : E) :
    S.metricInCoord q (W.chartExp x v) (fderiv ℝ (W.chartExp x) v w) (W.Φ 1 (x, v)).2 =
      S.metricInCoord q x w v := by
  set φ := extChartAt I q
  have hx_ball : x ∈ ball (φ q) W.rBall := W.eucBall_subset hx
  -- Choose `ε > 0` so `v + s • w ∈ ball 0 W.δVel` for `s ∈ Ioo (-ε) ε`.
  have hcont_vw : Continuous (fun s : ℝ ↦ v + s • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem_vw : (fun s : ℝ ↦ v + s • w) ⁻¹' ball (0 : E) W.δVel ∈ 𝓝 (0 : ℝ) :=
    hcont_vw.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hv)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hmem_vw
  -- Define the `C^∞` 2-parameter variation `α (s, t) := (W.Φ t (x, v + s • w)).1`.
  let α : ℝ × ℝ → E := fun p ↦ (W.Φ p.2 (x, v + p.1 • w)).1
  let vel : ℝ × ℝ → E := fun p ↦ (W.Φ p.2 (x, v + p.1 • w)).2
  have hdom_open : IsOpen (Ioo (-ε) ε ×ˢ Ioo (-2 : ℝ) 2) := isOpen_Ioo.prod isOpen_Ioo
  have hmaps_dom : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-2 : ℝ) 2,
      (p.2, (x, v + p.1 • w)) ∈ Ioo (-2 : ℝ) 2 ×ˢ (ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel) := by
    intro p hp
    refine ⟨hp.2, hx_ball, hεsub ?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hp.1
  have hΦ_comp : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ W.Φ p.2 (x, v + p.1 • w))
      (Ioo (-ε) ε ×ˢ Ioo (-2 : ℝ) 2) := by
    have harg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2, (x, v + p.1 • w)))
        (Ioo (-ε) ε ×ˢ Ioo (-2 : ℝ) 2) :=
      contDiffOn_snd.prodMk (contDiffOn_const.prodMk
        (contDiffOn_const.add (contDiffOn_fst.smul contDiffOn_const)))
    exact W.Φ_contDiff.comp harg hmaps_dom
  have hα_sm : ContDiffOn ℝ ∞ α (Ioo (-ε) ε ×ˢ Ioo (-2 : ℝ) 2) :=
    contDiff_fst.comp_contDiffOn hΦ_comp
  -- For every `(s, t)` in the domain, `∂_t α (s, t) = vel (s, t)` and
  -- `∂_t vel (s, t) = -Γ_q(α (s, t))(vel (s, t), vel (s, t))`.
  have hode_at (p : ℝ × ℝ) (hp : p ∈ Ioo (-ε) ε ×ˢ Ioo (-2 : ℝ) 2) :=
    W.Φ_ode p.2 hp.2 (x, v + p.1 • w) (hmaps_dom p hp).2
  have hαt_hd (p : ℝ × ℝ) (hp : p ∈ Ioo (-ε) ε ×ˢ Ioo (-2 : ℝ) 2) :
      HasDerivAt (fun t ↦ α (p.1, t)) (vel p) p.2 :=
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt p.2 (hode_at p hp).2
  have hvelt_hd (p : ℝ × ℝ) (hp : p ∈ Ioo (-ε) ε ×ˢ Ioo (-2 : ℝ) 2) :
      HasDerivAt (fun t ↦ vel (p.1, t)) (-S.christoffel q (α p) (vel p) (vel p)) p.2 :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt p.2 (hode_at p hp).2
  -- Conservation of `G(α (s, t))(vel (s, t), vel (s, t)) = G(x)(v + s • w, v + s • w)` for all `s,
  -- t`.
  -- Helper: differentiate `r ↦ S.metricInCoord q (β r) (A r) (B r)` at `r₀` given `β r₀ = z₀ ∈
  -- φ.target`.
  let bas := Module.finBasis ℝ E
  have hbil_deriv : ∀ {z₀ : E} {β A B : ℝ → E} {r₀ : ℝ} {β' A' B' : E},
      z₀ ∈ φ.target → β r₀ = z₀ → HasDerivAt β β' r₀ → HasDerivAt A A' r₀ → HasDerivAt B B' r₀ →
      HasDerivAt (fun r ↦ S.metricInCoord q (β r) (A r) (B r))
        (S.metricInCoord q z₀ (A' + S.christoffel q z₀ β' (A r₀)) (B r₀) +
          S.metricInCoord q z₀ (A r₀) (B' + S.christoffel q z₀ β' (B r₀))) r₀ := by
    intro z₀ β A B r₀ β' A' B' hz₀ hβ0 hβ hA hB
    have hEq : (fun r ↦ S.metricInCoord q (β r) (A r) (B r)) =
        fun r ↦ ∑ i, ∑ j, (bas.repr (A r) i * bas.repr (B r) j) *
          S.metricInCoord q (β r) (bas i) (bas j) := by
      funext r; exact metricInCoord_eq_sum_basis S q (β r) (A r) (B r)
    rw [hEq]
    have hterm (i j) : HasDerivAt
        (fun r ↦ (bas.repr (A r) i * bas.repr (B r) j) * S.metricInCoord q (β r) (bas i) (bas j))
        ((bas.repr A' i * bas.repr (B r₀) j + bas.repr (A r₀) i * bas.repr B' j) *
            S.metricInCoord q z₀ (bas i) (bas j) +
          (bas.repr (A r₀) i * bas.repr (B r₀) j) *
            (S.metricInCoord q z₀ (S.christoffel q z₀ β' (bas i)) (bas j) +
              S.metricInCoord q z₀ (bas i) (S.christoffel q z₀ β' (bas j)))) r₀ := by
      have hAi : HasDerivAt (fun r ↦ bas.repr (A r) i) (bas.repr A' i) r₀ :=
        (LinearMap.toContinuousLinearMap (bas.coord i)).hasFDerivAt.comp_hasDerivAt r₀ hA
      have hBj : HasDerivAt (fun r ↦ bas.repr (B r) j) (bas.repr B' j) r₀ :=
        (LinearMap.toContinuousLinearMap (bas.coord j)).hasFDerivAt.comp_hasDerivAt r₀ hB
      have hGij : HasDerivAt (fun r ↦ S.metricInCoord q (β r) (bas i) (bas j))
          (S.metricInCoord q z₀ (S.christoffel q z₀ β' (bas i)) (bas j) +
            S.metricInCoord q z₀ (bas i) (S.christoffel q z₀ β' (bas j))) r₀ := by
        have hd : DifferentiableAt ℝ (fun z ↦ S.metricInCoord q z (bas i) (bas j)) z₀ :=
          ((((S.contDiffOn_metricInCoord q).clm_apply (contDiffOn_const (c := bas i))).clm_apply
            (contDiffOn_const (c := bas j))).contDiffAt
            ((isOpen_extChartAt_target q).mem_nhds hz₀)).differentiableAt (by simp)
        have h1 := (hβ0.symm ▸ hd).hasFDerivAt.comp_hasDerivAt r₀ hβ
        rw [hβ0, S.fderiv_metricInCoord hz₀ β' (bas i) (bas j)] at h1
        exact h1
      have hm : HasDerivAt
          (fun r ↦ (bas.repr (A r) i * bas.repr (B r) j) * S.metricInCoord q (β r) (bas i) (bas j))
          ((bas.repr A' i * bas.repr (B r₀) j + bas.repr (A r₀) i * bas.repr B' j) *
              S.metricInCoord q (β r₀) (bas i) (bas j) +
            (bas.repr (A r₀) i * bas.repr (B r₀) j) *
              (S.metricInCoord q z₀ (S.christoffel q z₀ β' (bas i)) (bas j) +
                S.metricInCoord q z₀ (bas i) (S.christoffel q z₀ β' (bas j)))) r₀ :=
        (hAi.mul hBj).mul hGij
      exact hm.congr_deriv (by rw [hβ0])
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j
    refine hsum.congr_deriv ?_
    have hreL (u₁ u₂ : E) : ∑ i, ∑ j, (bas.repr u₁ i * bas.repr u₂ j) *
        S.metricInCoord q z₀ (S.christoffel q z₀ β' (bas i)) (bas j) =
        S.metricInCoord q z₀ (S.christoffel q z₀ β' u₁) u₂ := by
      conv_rhs => rw [← bas.sum_repr u₁, ← bas.sum_repr u₂]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hreR (u₁ u₂ : E) : ∑ i, ∑ j, (bas.repr u₁ i * bas.repr u₂ j) *
        S.metricInCoord q z₀ (bas i) (S.christoffel q z₀ β' (bas j)) =
        S.metricInCoord q z₀ u₁ (S.christoffel q z₀ β' u₂) := by
      conv_rhs => rw [← bas.sum_repr u₁, ← bas.sum_repr u₂]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hdist : (∑ i, ∑ j,
        ((bas.repr A' i * bas.repr (B r₀) j + bas.repr (A r₀) i * bas.repr B' j) *
            S.metricInCoord q z₀ (bas i) (bas j) +
          (bas.repr (A r₀) i * bas.repr (B r₀) j) *
            (S.metricInCoord q z₀ (S.christoffel q z₀ β' (bas i)) (bas j) +
              S.metricInCoord q z₀ (bas i) (S.christoffel q z₀ β' (bas j))))) =
        (∑ i, ∑ j, (bas.repr A' i * bas.repr (B r₀) j) * S.metricInCoord q z₀ (bas i) (bas j)) +
        (∑ i, ∑ j, (bas.repr (A r₀) i * bas.repr B' j) * S.metricInCoord q z₀ (bas i) (bas j)) +
        (∑ i, ∑ j, (bas.repr (A r₀) i * bas.repr (B r₀) j) *
          S.metricInCoord q z₀ (S.christoffel q z₀ β' (bas i)) (bas j)) +
        (∑ i, ∑ j, (bas.repr (A r₀) i * bas.repr (B r₀) j) *
          S.metricInCoord q z₀ (bas i) (S.christoffel q z₀ β' (bas j))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdist, ← metricInCoord_eq_sum_basis S q z₀ A' (B r₀),
      ← metricInCoord_eq_sum_basis S q z₀ (A r₀) B', hreL, hreR]
    simp only [map_add, add_apply]
    ring
  have hspeed_const : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Icc (0 : ℝ) 1,
      S.metricInCoord q (α (s, t)) (vel (s, t)) (vel (s, t)) =
        S.metricInCoord q x (v + s • w) (v + s • w) := by
    intro s hs t ht
    have hderiv0 : ∀ r ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ S.metricInCoord q (α (s, τ)) (vel (s, τ)) (vel (s, τ))) 0 r := by
      intro r hr
      have hpr : (s, r) ∈ Ioo (-ε) ε ×ˢ Ioo (-2 : ℝ) 2 :=
        ⟨hs, by linarith [hr.1], by linarith [hr.2]⟩
      have h1 := hbil_deriv (hode_at (s, r) hpr).1 rfl (hαt_hd (s, r) hpr)
        (hvelt_hd (s, r) hpr) (hvelt_hd (s, r) hpr)
      refine h1.congr_deriv ?_
      rw [neg_add_cancel, map_zero, zero_apply, map_zero, add_zero]
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hderiv0 r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hderiv0 r hr).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc zero_lt_one r hr)]
        ext; simp)
      ht ⟨le_rfl, zero_le_one⟩
    have h0 : W.Φ 0 (x, v + s • w) = (x, v + s • w) :=
      W.Φ_zero (x, v + s • w) (hmaps_dom (s, 0) ⟨hs, by norm_num, by norm_num⟩).2
    have hα0 : α (s, 0) = x := congrArg Prod.fst h0
    have hvel0 : vel (s, 0) = v + s • w := congrArg Prod.snd h0
    rw [hconst, hα0, hvel0]
  -- Now differentiate `t ↦ f t := G(α(0, t))(∂_s α(0, t), vel(0, t))` on `[0, 1]`.
  let J : ℝ → E := fun t ↦ deriv (fun s ↦ α (s, t)) 0
  let f : ℝ → ℝ := fun t ↦ S.metricInCoord q (α (0, t)) (J t) (vel (0, t))
  have hf_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (S.metricInCoord q x w v) t := by
    intro t ht
    have hpt : ((0 : ℝ), t) ∈ Ioo (-ε) ε ×ˢ Ioo (-2 : ℝ) 2 :=
      ⟨⟨by linarith, hε⟩, by linarith [ht.1], by linarith [ht.2]⟩
    have hmem : α (0, t) ∈ φ.target := (hode_at (0, t) hpt).1
    have hα_c2 : ContDiffAt ℝ 2 α (0, t) :=
      (hα_sm.of_le (by simp)).contDiffAt (hdom_open.mem_nhds hpt)
    have hJ_hd : HasDerivAt J (deriv (fun s ↦ vel (s, t)) 0) t := by
      have hα_d2 : DifferentiableAt ℝ (fderiv ℝ α) (0, t) :=
        (hα_c2.fderiv_right (by norm_num)).differentiableAt one_ne_zero
      have hα_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), t), DifferentiableAt ℝ α p :=
        (hα_c2.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
      have hJ_eq : J =ᶠ[𝓝 t] fun r ↦ fderiv ℝ α (0, r) (1, 0) := by
        have hc : ContinuousAt (fun r : ℝ ↦ ((0 : ℝ), r)) t :=
          continuousAt_const.prodMk continuousAt_id
        filter_upwards [hc.eventually hα_ev] with r hr
        have hp : HasDerivAt (fun s : ℝ ↦ (s, r)) ((1, 0) : ℝ × ℝ) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) r)
        exact (hr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp).deriv
      have hpair_t : HasDerivAt (fun r : ℝ ↦ ((0 : ℝ), r)) ((0, 1) : ℝ × ℝ) t :=
        (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
      have hJ_d := ((ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp ((0 : ℝ), t)
        hα_d2.hasFDerivAt).comp_hasDerivAt t hpair_t
      have hschwarz : fderiv ℝ (fderiv ℝ α) (0, t) (0, 1) (1, 0) =
          fderiv ℝ (fderiv ℝ α) (0, t) (1, 0) (0, 1) :=
        (hα_c2.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
      have hvel_s : deriv (fun s ↦ vel (s, t)) 0 = fderiv ℝ (fderiv ℝ α) (0, t) (1, 0) (0, 1) := by
        have hveq : (fun s ↦ vel (s, t)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ fderiv ℝ α (s, t) (0, 1) := by
          have hc : ContinuousAt (fun s : ℝ ↦ (s, t)) (0 : ℝ) :=
            continuousAt_id.prodMk continuousAt_const
          filter_upwards [hc.eventually (hdom_open.mem_nhds hpt), hc.eventually hα_ev] with s hsd hs
          have hp : HasDerivAt (fun r : ℝ ↦ (s, r)) ((0, 1) : ℝ × ℝ) t :=
            (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
          have h1 := (hαt_hd (s, t) hsd).deriv
          have h2 := (hs.hasFDerivAt.comp_hasDerivAt t hp).deriv
          exact h1.symm.trans h2
        have hpair_s : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1, 0) : ℝ × ℝ) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
        have hds := ((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp ((0 : ℝ), t)
          hα_d2.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hpair_s
        exact (hds.congr_of_eventuallyEq hveq).deriv
      rw [hvel_s, ← hschwarz]
      exact hJ_d.congr_of_eventuallyEq hJ_eq
    have hf_d1 := hbil_deriv hmem rfl (hαt_hd (0, t) hpt) hJ_hd (hvelt_hd (0, t) hpt)
    have hαs_hd : HasDerivAt (fun s ↦ α (s, t)) (J t) (0 : ℝ) := by
      have h1 : DifferentiableAt ℝ α (0, t) := hα_c2.differentiableAt (by norm_num)
      have hp : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1, 0) : ℝ × ℝ) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
      have h2 := h1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
      have hEq : deriv (fun s ↦ α (s, t)) 0 = fderiv ℝ α (0, t) (1, 0) := h2.deriv
      rw [show J t = fderiv ℝ α (0, t) (1, 0) from hEq]
      exact h2
    have hvels_hd : HasDerivAt (fun s ↦ vel (s, t)) (deriv (fun s ↦ vel (s, t)) 0) (0 : ℝ) := by
      have hvel_sm : ContDiffOn ℝ ∞ vel (Ioo (-ε) ε ×ˢ Ioo (-2 : ℝ) 2) :=
        contDiff_snd.comp_contDiffOn hΦ_comp
      have h1 : DifferentiableAt ℝ vel (0, t) :=
        (hvel_sm.contDiffAt (hdom_open.mem_nhds hpt)).differentiableAt (by simp)
      have hp : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1, 0) : ℝ × ℝ) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
      have h2 := h1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
      have hEq : deriv (fun s ↦ vel (s, t)) 0 = fderiv ℝ vel (0, t) (1, 0) := h2.deriv
      rw [hEq]; exact h2
    have hs_d1 := hbil_deriv hmem rfl hαs_hd hvels_hd hvels_hd
    have hs_rhs : HasDerivAt (fun s : ℝ ↦ S.metricInCoord q x (v + s • w) (v + s • w))
        (2 * S.metricInCoord q x w v) (0 : ℝ) := by
      have hquad : (fun s : ℝ ↦ S.metricInCoord q x (v + s • w) (v + s • w)) =
          fun s ↦ S.metricInCoord q x v v + 2 * S.metricInCoord q x w v * s +
            S.metricInCoord q x w w * s ^ 2 := by
        funext s
        simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
          S.metricInCoord_symm q x v w]
        ring
      rw [hquad]
      have h1 := ((hasDerivAt_const (0 : ℝ) (S.metricInCoord q x v v)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * S.metricInCoord q x w v))).add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (S.metricInCoord q x w w))
      refine h1.congr_deriv ?_
      ring
    have hs_eq : (fun s : ℝ ↦ S.metricInCoord q x (v + s • w) (v + s • w)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ S.metricInCoord q (α (s, t)) (vel (s, t)) (vel (s, t)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩) fun s hs ↦
        (hspeed_const s hs t ht).symm
    have huniq := (hs_d1.congr_of_eventuallyEq hs_eq).unique hs_rhs
    refine hf_d1.congr_deriv ?_
    rw [S.christoffel_symm (vel (0, t)) (J t)]
    rw [S.metricInCoord_symm q (α (0, t)) (vel (0, t))
      (deriv (fun s ↦ vel (s, t)) 0 + S.christoffel q (α (0, t)) (J t) (vel (0, t)))] at huniq
    rw [neg_add_cancel, map_zero, add_zero]
    linarith
  have hg_const : f 1 - 1 * S.metricInCoord q x w v = f 0 - 0 * S.metricInCoord q x w v := by
    have hd0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r ↦ f r - r * S.metricInCoord q x w v) 0 t := by
      intro t ht
      have h1 := (hf_hd t ht).sub ((hasDerivAt_id t).mul_const (S.metricInCoord q x w v))
      exact h1.congr_deriv (by ring)
    exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hd0 r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hd0 r hr).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc zero_lt_one r hr)]
        ext; simp)
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  have hf0 : f 0 = 0 := by
    have hα0 : (fun s ↦ α (s, 0)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ x :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩) fun s hs ↦
        congrArg Prod.fst (W.Φ_zero (x, v + s • w)
          (hmaps_dom (s, 0) ⟨hs, by norm_num, by norm_num⟩).2)
    have hJ0 : J 0 = 0 := by
      dsimp only [J]; rw [hα0.deriv_eq]; exact deriv_const (0 : ℝ) x
    dsimp only [f]; rw [hJ0, map_zero, zero_apply]
  have hJ1 : J 1 = fderiv ℝ (W.chartExp x) v w := by
    have hce_d : DifferentiableAt ℝ (W.chartExp x) v := by
      have h1 : ContDiffOn ℝ ∞ (W.chartExp x) (ball (0 : E) W.δVel) :=
        contDiff_fst.comp_contDiffOn
          (W.Φ_contDiff.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
            (fun u hu ↦ ⟨⟨by norm_num, by norm_num⟩, hx_ball, hu⟩))
      exact (h1.contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
    have hvw : HasDerivAt (fun s : ℝ ↦ v + s • w) w (0 : ℝ) := by
      have h1 := (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
      exact h1.congr_deriv (by simp)
    have hv0 : v + (0 : ℝ) • w = v := by simp
    have h1 := (hv0.symm ▸ hce_d.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hvw
    rw [hv0] at h1
    exact h1.deriv
  have hf1 : f 1 = S.metricInCoord q x w v := by linarith
  have hα1 : α (0, 1) = W.chartExp x v := by simp [α, chartExp]
  have hvel1 : vel (0, 1) = (W.Φ 1 (x, v)).2 := by simp [vel]
  dsimp only [f] at hf1
  rwa [hJ1, hα1, hvel1] at hf1

/-- The quadratic distance function `Q_x(y) = g_x(log_x y, log_x y)` on `W.coordSet`. -/
def quad (x y : E) : ℝ := S.metricInCoord q x (W.log x y) (W.log x y)

/-- **Gradient of `Q_x(y) = g_x(log_x y, log_x y)`** via the Gauss Lemma:
`D_y(Q_x)(y)(w) = 2 * G(y)(w, (Φ 1 (x, log x y)).2)`. -/
theorem hasFDerivAt_quad [T2Space M] [I.Boundaryless] {x y : E}
    (hx : x ∈ W.coordSet) (hy : y ∈ W.coordSet) :
    HasFDerivAt (W.quad x)
      ((2 : ℝ) • S.metricInCoord q y (W.Φ 1 (x, W.log x y)).2) y := by
  have hlog_sm : ContDiffAt ℝ ∞ (W.log x) y :=
    (W.log_contDiff.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun z hz ↦ ⟨hx, hz⟩)).contDiffAt (W.isOpen_coordSet.mem_nhds hy)
  have hlog_d : DifferentiableAt ℝ (W.log x) y := hlog_sm.differentiableAt (by simp)
  have hQ_d : HasFDerivAt (W.quad x)
      ((2 : ℝ) • ((S.metricInCoord q x (W.log x y)).comp (fderiv ℝ (W.log x) y))) y := by
    have hbil : HasFDerivAt (fun u : E ↦ S.metricInCoord q x u u)
        ((2 : ℝ) • S.metricInCoord q x (W.log x y)) (W.log x y) := by
      have h1 := ((S.metricInCoord q x).hasFDerivAt (x := W.log x y)).clm_apply
        (hasFDerivAt_id (W.log x y))
      refine h1.congr_fderiv ?_
      ext u
      simp [S.metricInCoord_symm q x u (W.log x y), two_mul]
    have hcomp := hbil.comp y hlog_d.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext u; simp
  refine hQ_d.congr_fderiv ?_
  ext w
  have hce_d : DifferentiableAt ℝ (W.chartExp x) (W.log x y) := by
    have h1 : ContDiffOn ℝ ∞ (W.chartExp x) (ball (0 : E) W.δVel) :=
      contDiff_fst.comp_contDiffOn
        (W.Φ_contDiff.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
          (fun u hu ↦ ⟨⟨by norm_num, by norm_num⟩, W.eucBall_subset hx, hu⟩))
    exact (h1.contDiffAt (isOpen_ball.mem_nhds (W.log_mem_ball x y hx hy))).differentiableAt
      (by simp)
  have hcomp_id : id =ᶠ[𝓝 y] fun z ↦ W.chartExp x (W.log x z) :=
    Filter.eventually_of_mem (W.isOpen_coordSet.mem_nhds hy) fun z hz ↦ (W.exp_log x z hx hz).symm
  have hid_fderiv := ((hce_d.hasFDerivAt.comp y hlog_d.hasFDerivAt).congr_of_eventuallyEq
    hcomp_id).unique (hasFDerivAt_id y)
  have hw_eq : fderiv ℝ (W.chartExp x) (W.log x y) (fderiv ℝ (W.log x) y w) = w := by
    simpa using congrArg (fun L : E →L[ℝ] E ↦ L w) hid_fderiv
  have hgauss := W.gauss_lemma hx (W.log_mem_ball x y hx hy) (fderiv ℝ (W.log x) y w)
  have hexp_eq : W.chartExp x (W.log x y) = y := W.exp_log x y hx hy
  rw [hexp_eq, hw_eq] at hgauss
  simp only [smul_apply, comp_apply, smul_eq_mul, S.metricInCoord_symm q x (W.log x y),
    S.metricInCoord_symm q y (W.Φ 1 (x, W.log x y)).2]
  rw [hgauss]

/-! ### Local characterization of `I⁺_U`, push-up, and corner push-up -/

/-- Convenience predicate: coordinate vector `v` at `x ∈ W.coordSet` is future timelike. -/
def IsCoordFutureTimelike (_W : S.WhiteheadNbhd q) (x v : E) : Prop :=
  S.metricInCoord q x v v < 0 ∧
  S.metricInCoord q x v
    ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ
      ((extChartAt I q).symm x) (S.timeOrientation ((extChartAt I q).symm x))) < 0

/-- Convenience predicate: coordinate vector `v` at `x ∈ W.coordSet` is future causal (or zero). -/
def IsCoordFutureCausalOrZero (_W : S.WhiteheadNbhd q) (x v : E) : Prop :=
  S.metricInCoord q x v v ≤ 0 ∧
  S.metricInCoord q x v
    ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ
      ((extChartAt I q).symm x) (S.timeOrientation ((extChartAt I q).symm x))) ≤ 0

lemma isCoordFutureTimelike_iff [I.Boundaryless] {x : E} (hx : x ∈ W.coordSet) (v : E) :
    W.IsCoordFutureTimelike x v ↔
      S.IsFutureTimelike ((extChartAt I q).symm x)
        ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v) := by
  have hxt : x ∈ (extChartAt I q).target := W.coordSet_subset_target hx
  have hbase : (extChartAt I q).symm x ∈ (trivializationAt E (TangentSpace I) q).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I q).map_target hxt
  have hT : (trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x)
      ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ
        ((extChartAt I q).symm x) (S.timeOrientation ((extChartAt I q).symm x))) =
      S.timeOrientation ((extChartAt I q).symm x) := by
    rw [Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) q) hbase,
      (trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem ℝ hbase]
    exact (trivializationAt E (TangentSpace I) q).symm_apply_apply_mk hbase _
  simp only [IsCoordFutureTimelike, IsFutureTimelike, IsTimelike, S.metricInCoord_apply, hT]

/-- If `W.log x y` is future timelike at `x`, then `φ.symm x ≪ φ.symm y` (via the radial
geodesic staying inside `W.set`). -/
theorem chronologicallyPrecedes_of_log_futureTimelike [T2Space M] [I.Boundaryless]
    {x y : E} (hx : x ∈ W.coordSet) (hy : y ∈ W.coordSet)
    (hlog : W.IsCoordFutureTimelike x (W.log x y)) :
    S.ChronologicallyPrecedes ((extChartAt I q).symm x) ((extChartAt I q).symm y) := by
  have hgeo := W.isGeodesicVelocityCurveOn_radialGeoVel hx hy
  have hz : (x, W.log x y) ∈ ball (extChartAt I q q) W.rBall ×ˢ ball (0 : E) W.δVel :=
    ⟨W.eucBall_subset hx, W.log_mem_ball x y hx hy⟩
  have hu0 : W.radialGeoVel x y 0 =
      ⟨(extChartAt I q).symm x,
        (trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) (W.log x y)⟩ := by
    dsimp only [radialGeoVel]; rw [W.Φ_zero _ hz]
  have ha_tl : S.IsFutureTimelike (W.radialGeoVel x y 0).proj (W.radialGeoVel x y 0).snd := by
    rw [hu0]; exact (W.isCoordFutureTimelike_iff hx _).mp hlog
  refine ⟨fun t ↦ (W.radialGeoVel x y t).proj, 0, 1,
    by dsimp only; rw [hu0], by dsimp only [radialGeoVel]; rw [W.exp_log x y hx hy], zero_lt_one,
    (S.contMDiffOn_proj_of_isGeodesicVelocityCurveOn zero_lt_one hgeo).continuousOn,
    ∅, by simp, fun c d hc hcd hd _ ↦ ?_⟩
  have hsub : Icc c d ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc hd
  refine ⟨(S.contMDiffOn_proj_of_isGeodesicVelocityCurveOn zero_lt_one hgeo).mono hsub, fun t ht ↦
    ?_⟩
  have hmf : mfderivWithin 𝓘(ℝ, ℝ) I (fun r ↦ (W.radialGeoVel x y r).proj) (Icc c d) t (1 : ℝ) =
      (W.radialGeoVel x y t).snd := by
    have h1 := ((hgeo.hasMFDerivWithinAt_proj t (hsub ht)).mono hsub).mfderivWithin
      (uniqueDiffOn_Icc hcd t ht).uniqueMDiffWithinAt
    rw [h1]; exact one_smul ℝ _
  rw [hmf]
  exact S.isFutureTimelike_of_isGeodesicVelocityCurveOn zero_lt_one hgeo ha_tl (hsub ht)

/-- **Local characterization of `I⁺_U` (`⊆` direction):** if a piecewise smooth future timelike
curve `γ` on `[a, b]` stays inside `W.set`, then `W.log (φ (γ a)) (φ (γ b))` is future timelike. -/
theorem log_futureTimelike_of_timelikeCurveOn [T2Space M] [I.Boundaryless]
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : S.IsFutureTimelikeCurveOn γ a b) (hin : ∀ t ∈ Icc a b, γ t ∈ W.set) :
    W.IsCoordFutureTimelike (extChartAt I q (γ a))
      (W.log (extChartAt I q (γ a)) (extChartAt I q (γ b))) := by
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  set x := φ (γ a)
  set α : ℝ → E := φ ∘ γ
  have hα_mem : ∀ t ∈ Icc a b, α t ∈ W.coordSet := fun t ht ↦ (W.mem_set_iff.mp (hin t ht)).2
  have hx : x ∈ W.coordSet := hα_mem a ⟨le_rfl, hab.le⟩
  -- For every smooth piece `[c, d] ⊆ [a, b]`, `α` is `C^∞` on `[c, d]` and `α'(t)` is future
  -- timelike.
  obtain ⟨_, hγ_cont, B, hBfin, hpiece⟩ := hγ
  have hα_cont : ContinuousOn α (Icc a b) := fun t ht ↦
    (continuousAt_extChartAt' (I := I)
      (by simpa [extChartAt_source] using (W.mem_set_iff.mp (hin t ht)).1)).comp_continuousWithinAt
      (hγ_cont t ht)
  have hα_piece : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → Disjoint (Ioo c d) B →
      ContDiffOn ℝ ∞ α (Icc c d) ∧
      ∀ t ∈ Icc c d, W.IsCoordFutureTimelike (α t) (derivWithin α (Icc c d) t) := by
    intro c d hac hcd hdb hdisj
    have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
    obtain ⟨hsm, hfut⟩ := hpiece c d hac hcd hdb hdisj
    have hα_sm : ContDiffOn ℝ ∞ α (Icc c d) := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ α (Icc c d) := fun t ht ↦
        (contMDiffAt_extChartAt' (W.mem_set_iff.mp (hin t (hsub ht))).1).comp_contMDiffWithinAt t
          (hsm t ht)
      exact contMDiffOn_iff_contDiffOn.mp h1
    refine ⟨hα_sm, fun t ht ↦ ?_⟩
    have hsrc : γ t ∈ (chartAt H q).source := (W.mem_set_iff.mp (hin t (hsub ht))).1
    have hbase : γ t ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc
    have hφd : HasMFDerivAt I 𝓘(ℝ, E) φ (γ t) (e.continuousLinearMapAt ℝ (γ t)) := by
      refine (hasMFDerivAt_extChartAt (I := I) hsrc).congr_mfderiv ?_
      ext w
      rw [mfderiv_chartAt_eq_tangentCoordChange hsrc,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc]
    have hmd := (hsm.mdifferentiableOn (by simp) t ht).hasMFDerivWithinAt
    have hcomp := hφd.comp_hasMFDerivWithinAt t hmd
    have hfd : HasFDerivWithinAt α
        ((e.continuousLinearMapAt ℝ (γ t)).comp (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t))
        (Icc c d) t := hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hcomp
    have hαd : derivWithin α (Icc c d) t =
        e.continuousLinearMapAt ℝ (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t (1 : ℝ)) :=
      hfd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hcd t ht)
    rw [W.isCoordFutureTimelike_iff (hα_mem t (hsub ht))]
    have hinv : φ.symm (α t) = γ t := φ.left_inv (by simpa [φ, extChartAt_source] using hsrc)
    rw [hinv, hαd, Trivialization.symmL_apply e hbase,
      e.continuousLinearMapAt_apply_of_mem ℝ hbase, e.symm_apply_apply_mk hbase]
    exact hfut t ht
  -- Step 1: `t ↦ W.ℓ (α t)` is strictly increasing on `[a, b]` (hence `α t ≠ x` for all `t ∈ (a,
  -- b]`).
  have hℓ_strict : ∀ t ∈ Ioc a b, W.ℓ x < W.ℓ (α t) := by
    intro t ht
    suffices hgen : ∀ n : ℕ, ∀ s r : ℝ, s ∈ Icc a b → r ∈ Icc a b → s < r →
        (B ∩ Ioo s r).ncard ≤ n → W.ℓ (α s) < W.ℓ (α r) from
      hgen (B ∩ Ioo a t).ncard a t ⟨le_rfl, hab.le⟩ ⟨ht.1.le, ht.2⟩ ht.1 le_rfl
    intro n
    induction n with
    | zero =>
      intro s r hs hr hsr hcard
      have hdisj : Disjoint (Ioo s r) B := by
        rw [Set.disjoint_iff]
        intro u ⟨hu1, hu2⟩
        have hfin' : (B ∩ Ioo s r).Finite := hBfin.subset fun z ⟨hzB, hz1, hz2⟩ ↦
          ⟨hzB, hs.1.trans hz1.le, hz2.le.trans hr.2⟩
        have hpos : 0 < (B ∩ Ioo s r).ncard := (Set.ncard_pos hfin').mpr ⟨u, hu2, hu1⟩
        omega
      obtain ⟨hα_sm, hα_tl⟩ := hα_piece s r hs.1 hsr hr.2 hdisj
      have hderiv_pos : ∀ u ∈ Icc s r, 0 < derivWithin (W.ℓ ∘ α) (Icc s r) u := by
        intro u hu
        have hαd := (hα_sm.differentiableOn (by simp) u hu).hasDerivWithinAt
        have hℓd := W.ℓ.hasFDerivAt.comp_hasDerivWithinAt u hαd
        rw [hℓd.derivWithin (uniqueDiffOn_Icc hsr u hu)]
        have htl := hα_tl u hu
        have hne : derivWithin α (Icc s r) u ≠ 0 := by
          intro h0; rw [h0] at htl; exact lt_irrefl 0 (by simpa [IsCoordFutureTimelike] using htl.1)
        have hlb := W.time_lower (α u) (hα_mem u (Icc_subset_Icc hs.1 hr.2 hu))
          (derivWithin α (Icc s r) u) htl.1.le htl.2.le
        exact lt_of_lt_of_le (mul_pos W.hcTime (norm_pos_iff.mpr hne)) hlb
      have hcont_ℓ : ContinuousOn (W.ℓ ∘ α) (Icc s r) :=
        W.ℓ.continuous.comp_continuousOn (hα_cont.mono (Icc_subset_Icc hs.1 hr.2))
      have hdiff_ℓ : ∀ u ∈ Ioo s r, DifferentiableAt ℝ (W.ℓ ∘ α) u := fun u hu ↦
        W.ℓ.differentiableAt.comp u
          ((hα_sm.differentiableOn (by simp) u ⟨hu.1.le, hu.2.le⟩).differentiableAt
            (Icc_mem_nhds hu.1 hu.2))
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (W.ℓ ∘ α) hsr hcont_ℓ
        (fun u hu ↦ (hdiff_ℓ u hu).differentiableWithinAt)
      have hc_pos : 0 < deriv (W.ℓ ∘ α) c := by
        have h1 := hderiv_pos c ⟨hc.1.le, hc.2.le⟩
        rwa [((hdiff_ℓ c hc).hasDerivAt.hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc hsr c ⟨hc.1.le, hc.2.le⟩), ← (hdiff_ℓ c hc).hasDerivAt.deriv] at h1
      rw [hmv, div_pos_iff_of_pos_right (sub_pos.mpr hsr)] at hc_pos
      dsimp only [Function.comp_def] at hc_pos
      linarith
    | succ k ih =>
      intro s r hs hr hsr hcard
      by_cases hemp : (B ∩ Ioo s r).Nonempty
      · obtain ⟨m, hmB, hms, hmr⟩ := hemp
        have hfin' : (B ∩ Ioo s r).Finite := hBfin.subset fun z ⟨hzB, hz1, hz2⟩ ↦
          ⟨hzB, hs.1.trans hz1.le, hz2.le.trans hr.2⟩
        have hm_mem : m ∈ B ∩ Ioo s r := ⟨hmB, hms, hmr⟩
        have hsub1 : B ∩ Ioo s m ⊂ B ∩ Ioo s r :=
          ⟨fun z ⟨hzB, hz1, hz2⟩ ↦ ⟨hzB, hz1, hz2.trans hmr⟩, fun h ↦ (h hm_mem).2.2.false⟩
        have hsub2 : B ∩ Ioo m r ⊂ B ∩ Ioo s r :=
          ⟨fun z ⟨hzB, hz1, hz2⟩ ↦ ⟨hzB, hms.trans hz1, hz2⟩, fun h ↦ (h hm_mem).2.1.false⟩
        have hc1 : (B ∩ Ioo s m).ncard ≤ k := Nat.le_of_lt_succ
          ((Set.ncard_lt_ncard hsub1 hfin').trans_le hcard)
        have hc2 : (B ∩ Ioo m r).ncard ≤ k := Nat.le_of_lt_succ
          ((Set.ncard_lt_ncard hsub2 hfin').trans_le hcard)
        have hm_Icc : m ∈ Icc a b := ⟨hs.1.trans hms.le, hmr.le.trans hr.2⟩
        exact (ih s m hs hm_Icc hms hc1).trans (ih m r hm_Icc hr hmr hc2)
      · rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact ih s r hs hr hsr (by simp [hemp])
  -- Step 2: Near `t = a`, `log x (α t)` is future timelike.
  have hnear_a : ∃ δ > 0, ∀ t ∈ Ioo a (min b (a + δ)), W.IsCoordFutureTimelike x (W.log x (α t)) :=
    by
    have hfin_ab : (B ∩ Ioo a b).Finite := hBfin.subset fun r ⟨hrB, h1, h2⟩ ↦ ⟨hrB, h1.le, h2.le⟩
    obtain ⟨d, hda, hdb, hdisj⟩ : ∃ d, a < d ∧ d ≤ b ∧ Disjoint (Ioo a d) B := by
      by_cases hemp : (B ∩ Ioo a b).Nonempty
      · obtain ⟨m, hm_fin, hm_min⟩ := hfin_ab.toFinset.exists_min_image id
          (by rwa [Set.Finite.toFinset_nonempty])
        have hm_mem : m ∈ B ∩ Ioo a b := (Set.Finite.mem_toFinset hfin_ab).mp hm_fin
        refine ⟨m, hm_mem.2.1, hm_mem.2.2.le, Set.disjoint_iff.mpr fun u ⟨hu1, hu2⟩ ↦ ?_⟩
        have hle :=
          hm_min u ((Set.Finite.mem_toFinset hfin_ab).mpr ⟨hu2, hu1.1, hu1.2.trans hm_mem.2.2⟩)
        dsimp only [id_eq] at hle
        linarith [hu1.2]
      · refine ⟨b, hab, le_rfl, Set.disjoint_iff.mpr fun u ⟨hu1, hu2⟩ ↦ hemp ⟨u, hu2, hu1⟩⟩
    obtain ⟨hα_sm, hα_tl⟩ := hα_piece a d le_rfl hda hdb hdisj
    have hlog_x : W.log x x = 0 := by
      have h0 : (W.Φ 1 (x, 0)).1 = x := by
        have hscale := (W.Φ_scale x (W.eucBall_subset hx) 0 (mem_ball_self W.hδVel) 0
          ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
        simpa [W.Φ_zero (x, 0) ⟨W.eucBall_subset hx, mem_ball_self W.hδVel⟩] using hscale
      have h := W.log_exp x 0 hx (mem_ball_self W.hδVel) (by rwa [h0])
      rwa [h0] at h
    have hlog_d_x : HasFDerivAt (W.log x) (ContinuousLinearMap.id ℝ E) x := by
      have hce_d0 : HasFDerivAt (W.chartExp x) (ContinuousLinearMap.id ℝ E) 0 := by
        have hce_sm : ContDiffAt ℝ ∞ (W.chartExp x) 0 :=
          (contDiff_fst.comp_contDiffOn
            (W.Φ_contDiff.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
              (fun u hu ↦ ⟨⟨by norm_num, by norm_num⟩, W.eucBall_subset hx, hu⟩))).contDiffAt
            (isOpen_ball.mem_nhds (mem_ball_self W.hδVel))
        refine (hce_sm.differentiableAt (by simp)).hasFDerivAt.congr_fderiv ?_
        ext w
        obtain ⟨c, hcpos, hcw⟩ : ∃ c : ℝ, 0 < c ∧ c • w ∈ ball (0 : E) W.δVel := by
          have hden : 0 < 2 * (‖w‖ + 1) := mul_pos two_pos (by linarith [norm_nonneg w])
          refine ⟨W.δVel / (2 * (‖w‖ + 1)), div_pos W.hδVel hden, ?_⟩
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos W.hδVel hden).le]
          have hlt : ‖w‖ < ‖w‖ + 1 := lt_add_one ‖w‖
          calc W.δVel / (2 * (‖w‖ + 1)) * ‖w‖
              ≤ W.δVel / (2 * (‖w‖ + 1)) * (‖w‖ + 1) :=
                mul_le_mul_of_nonneg_left hlt.le (div_nonneg W.hδVel.le hden.le)
            _ = W.δVel / 2 := by field_simp [hden.ne']
            _ < W.δVel := half_lt_self W.hδVel
        have h1 : HasDerivAt (fun s : ℝ ↦ W.chartExp x (s • (c • w)))
            (fderiv ℝ (W.chartExp x) 0 (c • w)) (0 : ℝ) := by
          have hs : HasDerivAt (fun s : ℝ ↦ s • (c • w)) (c • w) (0 : ℝ) := by
            have h := (hasDerivAt_id (0 : ℝ)).smul_const (c • w)
            exact h.congr_deriv (one_smul ℝ (c • w))
          have h0 : (0 : ℝ) • (c • w) = 0 := zero_smul ℝ (c • w)
          have hcomp :=
            (h0.symm ▸ (hce_sm.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hs
          rwa [h0] at hcomp
        have h2 : HasDerivWithinAt (fun s : ℝ ↦ W.chartExp x (s • (c • w))) (c • w) (Icc 0 1) 0 :=
          by
          have hode := W.Φ_ode 0 ⟨by norm_num, by norm_num⟩ (x, c • w) ⟨W.eucBall_subset hx, hcw⟩
          have hd0 : HasDerivWithinAt (fun s : ℝ ↦ (W.Φ s (x, c • w)).1) (c • w) (Icc 0 1) 0 := by
            have h :=
              ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              hode.2).hasDerivWithinAt
              (s := Icc 0 1)
            have h0v : (W.Φ 0 (x, c • w)).2 = c • w :=
              congrArg Prod.snd (W.Φ_zero (x, c • w) ⟨W.eucBall_subset hx, hcw⟩)
            exact h.congr_deriv (by exact h0v)
          refine hd0.congr (fun s hs ↦ ?_) ?_
          · have hsc :=
              (W.Φ_scale x (W.eucBall_subset hx) (c • w) hcw s hs 1 ⟨zero_le_one, le_rfl⟩).1
            simpa [chartExp] using hsc
          · have hsc := (W.Φ_scale x (W.eucBall_subset hx) (c • w) hcw 0 ⟨le_rfl, zero_le_one⟩ 1
              ⟨zero_le_one, le_rfl⟩).1
            simpa [chartExp] using hsc
        have heqc : fderiv ℝ (W.chartExp x) 0 (c • w) = c • w :=
          (h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl,
            zero_le_one⟩)).symm.trans
            (h2.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩))
        rw [map_smul] at heqc
        exact smul_right_injective E hcpos.ne' heqc
      have hlog_sm : ContDiffAt ℝ ∞ (W.log x) x :=
        (W.log_contDiff.comp (contDiffOn_const.prodMk contDiffOn_id)
          (fun z hz ↦ ⟨hx, hz⟩)).contDiffAt (W.isOpen_coordSet.mem_nhds hx)
      have hlog_d := hlog_sm.differentiableAt (by simp)
      have hcomp_id : id =ᶠ[𝓝 x] fun z ↦ W.chartExp x (W.log x z) :=
        Filter.eventually_of_mem (W.isOpen_coordSet.mem_nhds hx) fun z hz ↦
          (W.exp_log x z hx hz).symm
      have hce_d0' : HasFDerivAt (W.chartExp x) (ContinuousLinearMap.id ℝ E) (W.log x x) := by
        rw [hlog_x]; exact hce_d0
      have hcomp := (hce_d0'.comp x hlog_d.hasFDerivAt).congr_of_eventuallyEq hcomp_id
      have heq := hcomp.unique (hasFDerivAt_id x)
      rw [ContinuousLinearMap.id_comp] at heq
      rw [← heq]; exact hlog_d.hasFDerivAt
    have hα_da : HasDerivWithinAt α (derivWithin α (Icc a d) a) (Icc a d) a :=
      (hα_sm.differentiableOn (by simp) a ⟨le_rfl, hda.le⟩).hasDerivWithinAt
    have hv_da : HasDerivWithinAt (fun t ↦ W.log x (α t)) (derivWithin α (Icc a d) a) (Icc a d) a :=
      (hlog_d_x.comp_hasDerivWithinAt a hα_da).congr_deriv (by simp)
    have htend : Tendsto (fun t ↦ (t - a)⁻¹ • W.log x (α t)) (𝓝[Ioo a d] a)
        (𝓝 (derivWithin α (Icc a d) a)) := by
      have hsub : Ioo a d ⊆ Icc a d \ {a} := fun r hr ↦ ⟨⟨hr.1.le, hr.2.le⟩, hr.1.ne'⟩
      have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hv_da).mono_left (nhdsWithin_mono a hsub)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      have hαa : α a = x := rfl
      simp [slope, hαa, hlog_x, vsub_eq_sub]
    have htl0 := hα_tl a ⟨le_rfl, hda.le⟩
    have hcont_q : Continuous (fun v : E ↦ S.metricInCoord q x v v) :=
      (S.metricInCoord q x).continuous.clm_apply continuous_id
    have hcont_t : Continuous (fun v : E ↦ S.metricInCoord q x v
        (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x)))) :=
      (S.metricInCoord q x).continuous.clm_apply continuous_const
    have hopen_tl : IsOpen {v : E | W.IsCoordFutureTimelike x v} :=
      (isOpen_lt hcont_q continuous_const).inter (isOpen_lt hcont_t continuous_const)
    have hev : {t : ℝ | W.IsCoordFutureTimelike x ((t - a)⁻¹ • W.log x (α t))} ∈ 𝓝[Ioo a d] a :=
      htend.eventually (hopen_tl.mem_nhds htl0)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ', hδ', hδ'sub⟩ := hev
    refine ⟨min δ' (d - a), lt_min hδ' (sub_pos.mpr hda), fun t ht ↦ ?_⟩
    have htd : t ∈ Ioo a d := by
      have h1 := min_le_right b (a + min δ' (d - a))
      have h2 := min_le_right δ' (d - a)
      exact ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩
    have hdist : t ∈ ball a δ' := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      have h1 : t < a + min δ' (d - a) := lt_of_lt_of_le ht.2 (min_le_right _ _)
      linarith [min_le_left δ' (d - a)]
    set u : E := (t - a)⁻¹ • W.log x (α t)
    have hsc : W.IsCoordFutureTimelike x u := hδ'sub ⟨hdist, htd⟩
    have hpos : 0 < t - a := sub_pos.mpr ht.1
    have hsc_inv : W.log x (α t) = (t - a) • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    dsimp only [IsCoordFutureTimelike]
    rw [hsc_inv]
    refine ⟨?_, ?_⟩
    · simp only [map_smul, smul_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hpos (mul_neg_of_pos_of_neg hpos hsc.1)
    · simp only [map_smul, smul_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hpos hsc.2
  -- Step 3: Prove `W.IsCoordFutureTimelike x (W.log x (α t))` for ALL `t ∈ Ioc a b` via `sInf`.
  suffices hall : ∀ t ∈ Ioc a b, W.IsCoordFutureTimelike x (W.log x (α t)) from
    hall b ⟨hab, le_rfl⟩
  by_contra hnot
  push Not at hnot
  set Bad : Set ℝ := {t ∈ Ioc a b | ¬ W.IsCoordFutureTimelike x (W.log x (α t))}
  have hBad_ne : Bad.Nonempty := by
    obtain ⟨t, ht, hnt⟩ := hnot; exact ⟨t, ht, hnt⟩
  have hBad_bdd : BddBelow Bad := ⟨a, fun _ hr ↦ hr.1.1.le⟩
  set t₀ := sInf Bad
  obtain ⟨δ, hδ, hδ_tl⟩ := hnear_a
  have hle_t₀ : min b (a + δ) ≤ t₀ := by
    refine le_csInf hBad_ne fun r hr ↦ ?_
    by_contra hlt
    push Not at hlt
    exact hr.2 (hδ_tl r ⟨hr.1.1, hlt⟩)
  have hat₀ : a < t₀ := lt_of_lt_of_le (lt_min hab (by linarith)) hle_t₀
  have ht₀b : t₀ ≤ b := by
    obtain ⟨r, hr⟩ := hBad_ne
    exact (csInf_le hBad_bdd hr).trans hr.1.2
  -- Continuity of `t ↦ W.log x (α t)` on `[a, b]`.
  have hlog_cont : ContinuousOn (fun t ↦ W.log x (α t)) (Icc a b) := by
    have h1 : ContinuousOn (W.log x) W.coordSet :=
      (W.log_contDiff.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun z hz ↦ ⟨hx, hz⟩)).continuousOn
    exact h1.comp hα_cont hα_mem
  have hcont_q : Continuous (fun v : E ↦ S.metricInCoord q x v v) :=
    (S.metricInCoord q x).continuous.clm_apply continuous_id
  have hcont_t : Continuous (fun v : E ↦ S.metricInCoord q x v
      (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x)))) :=
    (S.metricInCoord q x).continuous.clm_apply continuous_const
  have htl_before : ∀ t ∈ Ioo a t₀, W.IsCoordFutureTimelike x (W.log x (α t)) := by
    intro t ht
    by_contra hnt
    have hmem : t ∈ Bad := ⟨⟨ht.1, ht.2.le.trans ht₀b⟩, hnt⟩
    have hle : t₀ ≤ t := csInf_le hBad_bdd hmem
    linarith [ht.2]
  set v₀ := W.log x (α t₀)
  have ht₀_Icc : t₀ ∈ Icc a b := ⟨hat₀.le, ht₀b⟩
  have hne_bot : (𝓝[Ioo a t₀] t₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hat₀.ne]
    exact ⟨hat₀.le, le_rfl⟩
  have hv₀_le : S.metricInCoord q x v₀ v₀ ≤ 0 := by
    have ht1 : Tendsto (fun t ↦ S.metricInCoord q x (W.log x (α t)) (W.log x (α t)))
        (𝓝[Ioo a t₀] t₀) (𝓝 (S.metricInCoord q x v₀ v₀)) :=
      (hcont_q.continuousAt.comp_continuousWithinAt (hlog_cont t₀ ht₀_Icc)).mono_left
        (nhdsWithin_mono t₀ (fun r hr ↦ ⟨hr.1.le, hr.2.le.trans ht₀b⟩))
    exact le_of_tendsto ht1 (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      (htl_before t ht).1.le)
  have hv₀_Tle : S.metricInCoord q x v₀
      (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) ≤ 0 := by
    have ht1 : Tendsto (fun t ↦ S.metricInCoord q x (W.log x (α t))
        (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))))
        (𝓝[Ioo a t₀] t₀) (𝓝 (S.metricInCoord q x v₀
          (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))))) :=
      (hcont_t.continuousAt.comp_continuousWithinAt (hlog_cont t₀ ht₀_Icc)).mono_left
        (nhdsWithin_mono t₀ (fun r hr ↦ ⟨hr.1.le, hr.2.le.trans ht₀b⟩))
    exact le_of_tendsto ht1 (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      (htl_before t ht).2.le)
  have hv₀_not_tl : ¬ W.IsCoordFutureTimelike x v₀ := by
    intro htl
    have hopen_tl : IsOpen {v : E | W.IsCoordFutureTimelike x v} :=
      (isOpen_lt hcont_q continuous_const).inter (isOpen_lt hcont_t continuous_const)
    have hev : {t : ℝ | W.IsCoordFutureTimelike x (W.log x (α t))} ∈ 𝓝[Icc a b] t₀ :=
      (hlog_cont t₀ ht₀_Icc).eventually (hopen_tl.mem_nhds htl)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨ρ', hρ', hρ'sub⟩ := hev
    have hlb : t₀ + ρ' / 2 ≤ sInf Bad := by
      refine le_csInf hBad_ne fun r hr ↦ ?_
      by_contra hlt
      push Not at hlt
      have hge : t₀ ≤ r := csInf_le hBad_bdd hr
      have hdist : r ∈ ball t₀ ρ' := by
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith
      exact hr.2 (hρ'sub ⟨hdist, ⟨hr.1.1.le, hr.1.2⟩⟩)
    linarith
  -- Moreover `v₀ ≠ 0` because `W.ℓ x < W.ℓ (α t₀)`.
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hαt₀_eq : α t₀ = x := by
      have h1 := W.exp_log x (α t₀) hx (hα_mem t₀ ht₀_Icc)
      rw [show W.log x (α t₀) = 0 from h0] at h1
      have h2 : (W.Φ 1 (x, 0)).1 = x := by
        have hs := (W.Φ_scale x (W.eucBall_subset hx) 0 (mem_ball_self W.hδVel) 0
          ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
        simpa [W.Φ_zero (x, 0) ⟨W.eucBall_subset hx, mem_ball_self W.hδVel⟩] using hs
      exact h1.symm.trans h2
    have hlt := hℓ_strict t₀ ⟨hat₀, ht₀b⟩
    rw [hαt₀_eq] at hlt
    exact lt_irrefl _ hlt
  -- Since `v₀ ≠ 0`, `G(x)(v₀, v₀) ≤ 0`, `G(x)(v₀, T_x) ≤ 0`, we MUST have `G(x)(v₀, T_x) < 0`
  -- (by `posDef_orthogonal_of_timelike`), and therefore `G(x)(v₀, v₀) = 0` (`v₀` is future null).
  have hxbase : φ.symm x ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using
      φ.map_target (W.coordSet_subset_target hx)
  have hv₀_symm_ne : e.symmL ℝ (φ.symm x) v₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (e.continuousLinearMapAt ℝ (φ.symm x)) h0
    rw [map_zero, Trivialization.symmL_apply e hxbase,
      e.continuousLinearMapAt_apply_of_mem ℝ hxbase, e.apply_mk_symm hxbase] at h1
    exact hv₀_ne h1
  have hv₀_Tlt : S.metricInCoord q x v₀
      (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) < 0 := by
    refine lt_of_le_of_ne hv₀_Tle fun heq0 ↦ ?_
    have hT_eq : e.symmL ℝ (φ.symm x)
        (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) =
        S.timeOrientation (φ.symm x) := by
      rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
      exact e.symm_apply_apply_mk hxbase _
    have horth : S.g (φ.symm x) (S.timeOrientation (φ.symm x)) (e.symmL ℝ (φ.symm x) v₀) = 0 := by
      rw [S.symm, ← hT_eq]; exact heq0
    have hpos :=
      S.posDef_orthogonal_of_timelike (S.timeOrientation_timelike (φ.symm x)) horth hv₀_symm_ne
    have hle : S.g (φ.symm x) (e.symmL ℝ (φ.symm x) v₀) (e.symmL ℝ (φ.symm x) v₀) ≤ 0 := hv₀_le
    linarith
  have hv₀_null : S.metricInCoord q x v₀ v₀ = 0 := by
    refine le_antisymm hv₀_le ?_
    by_contra hlt; push Not at hlt
    exact hv₀_not_tl ⟨hlt, hv₀_Tlt⟩
  -- Therefore the radial geodesic velocity at `t = 1` (`w₁ := (Φ 1 (x, v₀)).2`) is future null at
  -- `α t₀`.
  have hgeo := W.isGeodesicVelocityCurveOn_radialGeoVel hx (hα_mem t₀ ht₀_Icc)
  have hz₀ : (x, v₀) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel :=
    ⟨W.eucBall_subset hx, W.log_mem_ball x (α t₀) hx (hα_mem t₀ ht₀_Icc)⟩
  have hu0_null : S.IsFutureNull (W.radialGeoVel x (α t₀) 0).proj (W.radialGeoVel x (α t₀) 0).snd :=
    by
    have hu0 : W.radialGeoVel x (α t₀) 0 = ⟨φ.symm x, e.symmL ℝ (φ.symm x) v₀⟩ := by
      dsimp only [radialGeoVel, v₀]; rw [W.Φ_zero _ hz₀]
    rw [hu0]
    have hT_eq : e.symmL ℝ (φ.symm x)
        (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) =
        S.timeOrientation (φ.symm x) := by
      rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
      exact e.symm_apply_apply_mk hxbase _
    refine ⟨⟨hv₀_symm_ne, hv₀_null⟩, ?_⟩
    rw [← hT_eq]; exact hv₀_Tlt
  have hu1_null := S.isFutureNull_of_isGeodesicVelocityCurveOn zero_lt_one hgeo hu0_null
    ⟨zero_le_one, le_rfl⟩
  have hfin_at₀ : (B ∩ Ioo a t₀).Finite :=
    hBfin.subset fun r ⟨hrB, h1, h2⟩ ↦ ⟨hrB, h1.le, h2.le.trans ht₀b⟩
  obtain ⟨c, hac, hct₀, hdisj⟩ : ∃ c, a ≤ c ∧ c < t₀ ∧ Disjoint (Ioo c t₀) B := by
    by_cases hemp : (B ∩ Ioo a t₀).Nonempty
    · obtain ⟨m, hm_fin, hm_max⟩ := hfin_at₀.toFinset.exists_max_image id
        (by rwa [Set.Finite.toFinset_nonempty])
      have hm_mem : m ∈ B ∩ Ioo a t₀ := (Set.Finite.mem_toFinset hfin_at₀).mp hm_fin
      refine ⟨m, hm_mem.2.1.le, hm_mem.2.2, Set.disjoint_iff.mpr fun u ⟨hu1, hu2⟩ ↦ ?_⟩
      have hge :=
        hm_max u ((Set.Finite.mem_toFinset hfin_at₀).mpr ⟨hu2, hm_mem.2.1.trans hu1.1, hu1.2⟩)
      dsimp only [id_eq] at hge
      linarith [hu1.1]
    · refine ⟨a, le_rfl, hat₀, Set.disjoint_iff.mpr fun u ⟨hu1, hu2⟩ ↦ hemp ⟨u, hu2, hu1⟩⟩
  obtain ⟨hα_sm, hα_tl⟩ := hα_piece c t₀ hac hct₀ ht₀b hdisj
  have hQ_hd : HasDerivWithinAt (fun t ↦ W.quad x (α t))
      (2 * S.metricInCoord q (α t₀) (W.Φ 1 (x,
        v₀)).2 (derivWithin α (Icc c t₀) t₀)) (Icc c t₀) t₀ := by
    have h1 := (W.hasFDerivAt_quad hx (hα_mem t₀ ht₀_Icc)).comp_hasDerivWithinAt t₀
      ((hα_sm.differentiableOn (by simp) t₀ ⟨hct₀.le, le_rfl⟩).hasDerivWithinAt)
    exact h1.congr_deriv (by simp [v₀])
  have hderiv_neg : 2 * S.metricInCoord q (α t₀) (W.Φ 1 (x,
    v₀)).2 (derivWithin α (Icc c t₀) t₀) < 0 := by
    have htl_t₀ : S.IsFutureTimelike (φ.symm (α t₀))
        (e.symmL ℝ (φ.symm (α t₀)) (derivWithin α (Icc c t₀) t₀)) :=
      (W.isCoordFutureTimelike_iff (hα_mem t₀ ht₀_Icc) _).mp (hα_tl t₀ ⟨hct₀.le, le_rfl⟩)
    have hu1_null' : S.IsFutureNull (φ.symm (α t₀)) (e.symmL ℝ (φ.symm (α t₀)) (W.Φ 1 (x, v₀)).2) :=
      by
      have h1 : W.radialGeoVel x (α t₀) 1 =
          ⟨φ.symm (α t₀), e.symmL ℝ (φ.symm (α t₀)) (W.Φ 1 (x, v₀)).2⟩ := by
        dsimp only [radialGeoVel, v₀]; rw [W.exp_log x (α t₀) hx (hα_mem t₀ ht₀_Icc)]
      rwa [h1] at hu1_null
    have hneg :=
      S.g_futureTimelike_futureCausal_neg htl_t₀ ⟨⟨hu1_null'.1.1, hu1_null'.1.2.le⟩, hu1_null'.2⟩
    rw [S.symm] at hneg
    have hneg' : S.metricInCoord q (α t₀) (W.Φ 1 (x, v₀)).2 (derivWithin α (Icc c t₀) t₀) < 0 :=
      hneg
    linarith
  have hderiv_nonneg : 0 ≤ 2 * S.metricInCoord q (α t₀) (W.Φ 1 (x, v₀)).2
      (derivWithin α (Icc c t₀) t₀) := by
    have hsub : Ioo c t₀ ⊆ Icc c t₀ \ {t₀} := fun r hr ↦ ⟨⟨hr.1.le, hr.2.le⟩, hr.2.ne⟩
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hQ_hd).mono_left (nhdsWithin_mono t₀ hsub)
    have : (𝓝[Ioo c t₀] t₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hct₀.ne]
      exact ⟨hct₀.le, le_rfl⟩
    refine ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have hQneg : W.quad x (α t) < 0 := (htl_before t ⟨lt_of_le_of_lt hac ht.1, ht.2⟩).1
    have hQ0 : W.quad x (α t₀) = 0 := hv₀_null
    have hneg_denom : t - t₀ < 0 := sub_neg.mpr ht.2
    rw [slope_def_field, hQ0, sub_zero]
    exact div_nonneg_of_nonpos hQneg.le hneg_denom.le
  linarith

/-- **Local Push-Up (timelike then causal):** in `W.coordSet`, if `W.log x y` is future timelike
and `W.log y z` is future causal (or zero), then `W.log x z` is future timelike. -/
theorem pushUp_timelike_causal [T2Space M] [I.Boundaryless] {x y z : E}
    (hx : x ∈ W.coordSet) (hy : y ∈ W.coordSet) (hz : z ∈ W.coordSet)
    (hxy : W.IsCoordFutureTimelike x (W.log x y))
    (hyz : W.IsCoordFutureCausalOrZero y (W.log y z)) :
    W.IsCoordFutureTimelike x (W.log x z) := by
  by_cases hyz0 : W.log y z = 0
  · have heq : y = z := by
      have h1 := W.exp_log y z hy hz
      rw [hyz0] at h1
      have h2 : (W.Φ 1 (y, 0)).1 = y := by
        have hs := (W.Φ_scale y (W.eucBall_subset hy) 0 (mem_ball_self W.hδVel) 0
          ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
        simpa [W.Φ_zero (y, 0) ⟨W.eucBall_subset hy, mem_ball_self W.hδVel⟩] using hs
      exact h2.symm.trans h1
    rwa [← heq]
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  -- Along the radial geodesic `α(t) = (Φ t (y, log y z)).1` (`t ∈ [0, 1]`), `α(t) ∈ W.coordSet`.
  let α : ℝ → E := fun t ↦ (W.Φ t (y, W.log y z)).1
  have hα_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : α t ∈ W.coordSet := W.convex_geo y z hy hz t ht
  have hz_yz : (y, W.log y z) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel :=
    ⟨W.eucBall_subset hy, W.log_mem_ball y z hy hz⟩
  have hα0 : α 0 = y := congrArg Prod.fst (W.Φ_zero _ hz_yz)
  have hα1 : α 1 = z := W.exp_log y z hy hz
  -- `W.log y z` is nonzero future causal (`G(y)(v, v) ≤ 0`, `G(y)(v, T_y) < 0`).
  have hybase : φ.symm y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using
      φ.map_target (W.coordSet_subset_target hy)
  have hyz_symm_ne : e.symmL ℝ (φ.symm y) (W.log y z) ≠ 0 := by
    intro h0
    have h1 := congrArg (e.continuousLinearMapAt ℝ (φ.symm y)) h0
    rw [map_zero, Trivialization.symmL_apply e hybase,
      e.continuousLinearMapAt_apply_of_mem ℝ hybase, e.apply_mk_symm hybase] at h1
    exact hyz0 h1
  have hyz_Tlt : S.metricInCoord q y (W.log y z)
      (e.continuousLinearMapAt ℝ (φ.symm y) (S.timeOrientation (φ.symm y))) < 0 := by
    refine lt_of_le_of_ne hyz.2 fun heq0 ↦ ?_
    have hT_eq : e.symmL ℝ (φ.symm y)
        (e.continuousLinearMapAt ℝ (φ.symm y) (S.timeOrientation (φ.symm y))) =
        S.timeOrientation (φ.symm y) := by
      rw [Trivialization.symmL_apply e hybase, e.continuousLinearMapAt_apply_of_mem ℝ hybase]
      exact e.symm_apply_apply_mk hybase _
    have horth : S.g (φ.symm y) (S.timeOrientation (φ.symm y))
        (e.symmL ℝ (φ.symm y) (W.log y z)) = 0 := by rw [S.symm, ← hT_eq]; exact heq0
    have hpos := S.posDef_orthogonal_of_timelike (S.timeOrientation_timelike (φ.symm y))
      horth hyz_symm_ne
    have hle : S.g (φ.symm y) (e.symmL ℝ (φ.symm y) (W.log y z))
        (e.symmL ℝ (φ.symm y) (W.log y z)) ≤ 0 := hyz.1
    linarith
  have hgeo_yz := W.isGeodesicVelocityCurveOn_radialGeoVel hy hz
  have hvel_fc : ∀ t ∈ Icc (0 : ℝ) 1,
      S.IsFutureCausal (φ.symm (α t)) (e.symmL ℝ (φ.symm (α t)) (W.Φ t (y, W.log y z)).2) := by
    intro t ht
    have hT_eq : e.symmL ℝ (φ.symm y)
        (e.continuousLinearMapAt ℝ (φ.symm y) (S.timeOrientation (φ.symm y))) =
        S.timeOrientation (φ.symm y) := by
      rw [Trivialization.symmL_apply e hybase, e.continuousLinearMapAt_apply_of_mem ℝ hybase]
      exact e.symm_apply_apply_mk hybase _
    have hu0 : W.radialGeoVel y z 0 = ⟨φ.symm y, e.symmL ℝ (φ.symm y) (W.log y z)⟩ := by
      dsimp only [radialGeoVel]; rw [W.Φ_zero _ hz_yz]
    rcases lt_or_eq_of_le hyz.1 with hlt | heq0
    · have h0 : S.IsFutureTimelike (W.radialGeoVel y z 0).proj (W.radialGeoVel y z 0).snd := by
        rw [hu0]; exact ⟨hlt, by rw [← hT_eq]; exact hyz_Tlt⟩
      have htl := S.isFutureTimelike_of_isGeodesicVelocityCurveOn zero_lt_one hgeo_yz h0 ht
      have hne : (W.radialGeoVel y z t).snd ≠ 0 := by
        intro hzero; rw [hzero] at htl
        exact lt_irrefl 0 (by simpa [IsTimelike] using htl.1)
      exact ⟨⟨hne, htl.1.le⟩, htl.2⟩
    · have h0 : S.IsFutureNull (W.radialGeoVel y z 0).proj (W.radialGeoVel y z 0).snd := by
        rw [hu0]; exact ⟨⟨hyz_symm_ne, heq0⟩, by rw [← hT_eq]; exact hyz_Tlt⟩
      have hnl := S.isFutureNull_of_isGeodesicVelocityCurveOn zero_lt_one hgeo_yz h0 ht
      exact ⟨⟨hnl.1.1, hnl.1.2.le⟩, hnl.2⟩
  have hℓ_xy : W.ℓ x < W.ℓ y := by
    have htl := W.isGeodesicVelocityCurveOn_radialGeoVel hx hy
    set β : ℝ → E := fun t ↦ (W.Φ t (x, W.log x y)).1
    have hz_xy : (x, W.log x y) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel :=
      ⟨W.eucBall_subset hx, W.log_mem_ball x y hx hy⟩
    have hβ_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt β (W.Φ t (x, W.log x y)).2 t := fun t ht ↦
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t
        (W.Φ_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ hz_xy).2
    have hcont_ℓ : ContinuousOn (W.ℓ ∘ β) (Icc 0 1) :=
      W.ℓ.continuous.comp_continuousOn fun t ht ↦ (hβ_hd t ht).continuousAt.continuousWithinAt
    have hdiff_ℓ : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (W.ℓ ∘ β) t := fun t ht ↦
      W.ℓ.differentiableAt.comp t (hβ_hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (W.ℓ ∘ β) zero_lt_one hcont_ℓ
      (fun t ht ↦ (hdiff_ℓ t ht).differentiableWithinAt)
    have h0tl : S.IsFutureTimelike (W.radialGeoVel x y 0).proj (W.radialGeoVel x y 0).snd := by
      have hu0 : W.radialGeoVel x y 0 = ⟨φ.symm x, e.symmL ℝ (φ.symm x) (W.log x y)⟩ := by
        dsimp only [radialGeoVel]; rw [W.Φ_zero _ hz_xy]
      rw [hu0]; exact (W.isCoordFutureTimelike_iff hx _).mp hxy
    have hctl :=
      S.isFutureTimelike_of_isGeodesicVelocityCurveOn zero_lt_one htl h0tl ⟨hc.1.le, hc.2.le⟩
    have hctl' :=
      (W.isCoordFutureTimelike_iff (W.convex_geo x y hx hy c ⟨hc.1.le, hc.2.le⟩) _).mpr hctl
    have hne : (W.Φ c (x, W.log x y)).2 ≠ 0 := by
      intro h0; rw [h0] at hctl'; exact lt_irrefl 0 (by simpa [IsCoordFutureTimelike] using hctl'.1)
    have hlb := W.time_lower (β c) (W.convex_geo x y hx hy c ⟨hc.1.le, hc.2.le⟩)
      (W.Φ c (x, W.log x y)).2 hctl'.1.le hctl'.2.le
    have hderiv_c : deriv (W.ℓ ∘ β) c = W.ℓ (W.Φ c (x, W.log x y)).2 :=
      (W.ℓ.hasFDerivAt.comp_hasDerivAt c (hβ_hd c ⟨hc.1.le, hc.2.le⟩)).deriv
    rw [hderiv_c] at hmv
    have hβ0 : β 0 = x := congrArg Prod.fst (W.Φ_zero _ hz_xy)
    have hβ1 : β 1 = y := W.exp_log x y hx hy
    have hpos : 0 < W.ℓ (W.Φ c (x, W.log x y)).2 :=
      lt_of_lt_of_le (mul_pos W.hcTime (norm_pos_iff.mpr hne)) hlb
    have h1 : 0 < (W.ℓ y - W.ℓ x) / (1 - 0) := by
      rw [← hβ0, ← hβ1]; change 0 < ((W.ℓ ∘ β) 1 - (W.ℓ ∘ β) 0) / (1 - 0); rwa [← hmv]
    linarith
  have hℓ_α : ∀ t ∈ Icc (0 : ℝ) 1, W.ℓ y ≤ W.ℓ (α t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · rw [hα0]
    have hα_hd : ∀ r ∈ Icc (0 : ℝ) t, HasDerivAt α (W.Φ r (y, W.log y z)).2 r := fun r hr ↦
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r
        (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩ _ hz_yz).2
    have hcont_ℓ : ContinuousOn (W.ℓ ∘ α) (Icc 0 t) :=
      W.ℓ.continuous.comp_continuousOn fun r hr ↦ (hα_hd r hr).continuousAt.continuousWithinAt
    have hdiff_ℓ : ∀ r ∈ Ioo (0 : ℝ) t, DifferentiableAt ℝ (W.ℓ ∘ α) r := fun r hr ↦
      W.ℓ.differentiableAt.comp r (hα_hd r ⟨hr.1.le, hr.2.le⟩).differentiableAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (W.ℓ ∘ α) htpos hcont_ℓ
      (fun r hr ↦ (hdiff_ℓ r hr).differentiableWithinAt)
    have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le.trans ht.2⟩
    have hfc := hvel_fc c hc_Icc
    have hcmem := hα_mem c hc_Icc
    have hcbase : φ.symm (α c) ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using
        φ.map_target (W.coordSet_subset_target hcmem)
    have hT_eq : e.symmL ℝ (φ.symm (α c))
        (e.continuousLinearMapAt ℝ (φ.symm (α c)) (S.timeOrientation (φ.symm (α c)))) =
        S.timeOrientation (φ.symm (α c)) := by
      rw [Trivialization.symmL_apply e hcbase, e.continuousLinearMapAt_apply_of_mem ℝ hcbase]
      exact e.symm_apply_apply_mk hcbase _
    have hvv : S.metricInCoord q (α c) (W.Φ c (y, W.log y z)).2 (W.Φ c (y, W.log y z)).2 ≤ 0 :=
      hfc.1.2
    have hvT : S.metricInCoord q (α c) (W.Φ c (y, W.log y z)).2
        (e.continuousLinearMapAt ℝ (φ.symm (α c)) (S.timeOrientation (φ.symm (α c)))) ≤ 0 := by
      change S.g (φ.symm (α c)) (e.symmL ℝ (φ.symm (α c)) (W.Φ c (y, W.log y z)).2)
        (e.symmL ℝ (φ.symm (α c)) (e.continuousLinearMapAt ℝ (φ.symm (α c))
          (S.timeOrientation (φ.symm (α c))))) ≤ 0
      rw [hT_eq]
      exact hfc.2.le
    have hlb := W.time_lower (α c) hcmem (W.Φ c (y, W.log y z)).2 hvv hvT
    have hnonneg : 0 ≤ W.ℓ (W.Φ c (y, W.log y z)).2 :=
      le_trans (mul_nonneg W.hcTime.le (norm_nonneg _)) hlb
    have hderiv_c : deriv (W.ℓ ∘ α) c = W.ℓ (W.Φ c (y, W.log y z)).2 :=
      (W.ℓ.hasFDerivAt.comp_hasDerivAt c (hα_hd c ⟨hc.1.le, hc.2.le⟩)).deriv
    rw [hderiv_c] at hmv
    have h1 : 0 ≤ (W.ℓ (α t) - W.ℓ y) / (t - 0) := by
      rw [← hα0]; change 0 ≤ ((W.ℓ ∘ α) t - (W.ℓ ∘ α) 0) / (t - 0); rwa [← hmv]
    have h2 := (div_nonneg_iff.mp h1).resolve_right (fun h ↦ by linarith [h.2])
    linarith [h2.1]
  -- Now prove `W.IsCoordFutureTimelike x (W.log x (α t))` for ALL `t ∈ Icc 0 1` by `sInf`.
  suffices hall : ∀ t ∈ Icc (0 : ℝ) 1, W.IsCoordFutureTimelike x (W.log x (α t)) by
    simpa [hα1] using hall 1 ⟨zero_le_one, le_rfl⟩
  by_contra hnot
  push Not at hnot
  set Bad : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ¬ W.IsCoordFutureTimelike x (W.log x (α t))}
  have hBad_ne : Bad.Nonempty := by obtain ⟨t, ht, hnt⟩ := hnot; exact ⟨t, ht, hnt⟩
  have hBad_bdd : BddBelow Bad := ⟨0, fun _ hr ↦ hr.1.1⟩
  set t₀ := sInf Bad
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csInf hBad_ne fun _ hr ↦ hr.1.1,
      let ⟨r, hr⟩ := hBad_ne; (csInf_le hBad_bdd hr).trans hr.1.2⟩
  have hcont_q : Continuous (fun v : E ↦ S.metricInCoord q x v v) :=
    (S.metricInCoord q x).continuous.clm_apply continuous_id
  have hcont_t : Continuous (fun v : E ↦ S.metricInCoord q x v
      (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x)))) :=
    (S.metricInCoord q x).continuous.clm_apply continuous_const
  have hopen_tl : IsOpen {v : E | W.IsCoordFutureTimelike x v} :=
    (isOpen_lt hcont_q continuous_const).inter (isOpen_lt hcont_t continuous_const)
  have hα_cont : ContinuousOn α (Icc 0 1) := fun t ht ↦
    ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t
      (W.Φ_ode t ⟨by linarith [ht.1],
        by linarith [ht.2]⟩ _ hz_yz).2).continuousAt.continuousWithinAt
  have hlog_cont : ContinuousOn (fun t ↦ W.log x (α t)) (Icc 0 1) :=
    ((W.log_contDiff.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun u hu ↦ ⟨hx, hu⟩)).continuousOn).comp hα_cont hα_mem
  have hv₀_not_tl : ¬ W.IsCoordFutureTimelike x (W.log x (α t₀)) := by
    intro htl
    have hev : {t : ℝ | W.IsCoordFutureTimelike x (W.log x (α t))} ∈ 𝓝[Icc 0 1] t₀ :=
      (hlog_cont t₀ ht₀_Icc).eventually (hopen_tl.mem_nhds htl)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨ρ', hρ', hρ'sub⟩ := hev
    have hlb : t₀ + ρ' / 2 ≤ sInf Bad := by
      refine le_csInf hBad_ne fun r hr ↦ ?_
      by_contra hlt; push Not at hlt
      have hge : t₀ ≤ r := csInf_le hBad_bdd hr
      have hdist : r ∈ ball t₀ ρ' := by
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith
      exact hr.2 (hρ'sub ⟨hdist, hr.1⟩)
    linarith
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_Icc.1 (Ne.symm ?_)
    intro h0; rw [h0, hα0] at hv₀_not_tl; exact hv₀_not_tl hxy
  have htl_before : ∀ t ∈ Ico (0 : ℝ) t₀, W.IsCoordFutureTimelike x (W.log x (α t)) := by
    intro t ht
    by_contra hnt
    have hle : t₀ ≤ t := csInf_le hBad_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_Icc.2⟩, hnt⟩
    linarith [ht.2]
  set v₀ := W.log x (α t₀)
  have hne_bot : (𝓝[Ico (0 : ℝ) t₀] t₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₀_pos.ne]
    exact ⟨ht₀_pos.le, le_rfl⟩
  have hsub_co : Ico (0 : ℝ) t₀ ⊆ Icc 0 1 := fun r hr ↦ ⟨hr.1, hr.2.le.trans ht₀_Icc.2⟩
  have hv₀_le : S.metricInCoord q x v₀ v₀ ≤ 0 :=
    le_of_tendsto ((hcont_q.continuousAt.comp_continuousWithinAt (hlog_cont t₀ ht₀_Icc)).mono_left
      (nhdsWithin_mono t₀ hsub_co))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (htl_before t ht).1.le)
  have hv₀_Tle : S.metricInCoord q x v₀
      (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) ≤ 0 :=
    le_of_tendsto ((hcont_t.continuousAt.comp_continuousWithinAt (hlog_cont t₀ ht₀_Icc)).mono_left
      (nhdsWithin_mono t₀ hsub_co))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (htl_before t ht).2.le)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hαt₀_eq : α t₀ = x := by
      have h1 := W.exp_log x (α t₀) hx (hα_mem t₀ ht₀_Icc)
      rw [show W.log x (α t₀) = 0 from h0] at h1
      have h2 : (W.Φ 1 (x, 0)).1 = x := by
        have hs := (W.Φ_scale x (W.eucBall_subset hx) 0 (mem_ball_self W.hδVel) 0
          ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
        simpa [W.Φ_zero (x, 0) ⟨W.eucBall_subset hx, mem_ball_self W.hδVel⟩] using hs
      exact h1.symm.trans h2
    linarith [hℓ_α t₀ ht₀_Icc, hαt₀_eq ▸ hℓ_xy]
  have hxbase : φ.symm x ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using
      φ.map_target (W.coordSet_subset_target hx)
  have hv₀_symm_ne : e.symmL ℝ (φ.symm x) v₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (e.continuousLinearMapAt ℝ (φ.symm x)) h0
    rw [map_zero, Trivialization.symmL_apply e hxbase,
      e.continuousLinearMapAt_apply_of_mem ℝ hxbase, e.apply_mk_symm hxbase] at h1
    exact hv₀_ne h1
  have hv₀_Tlt : S.metricInCoord q x v₀
      (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) < 0 := by
    refine lt_of_le_of_ne hv₀_Tle fun heq0 ↦ ?_
    have hT_eq : e.symmL ℝ (φ.symm x)
        (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) =
        S.timeOrientation (φ.symm x) := by
      rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
      exact e.symm_apply_apply_mk hxbase _
    have horth : S.g (φ.symm x) (S.timeOrientation (φ.symm x)) (e.symmL ℝ (φ.symm x) v₀) = 0 := by
      rw [S.symm, ← hT_eq]; exact heq0
    have hpos :=
      S.posDef_orthogonal_of_timelike (S.timeOrientation_timelike (φ.symm x)) horth hv₀_symm_ne
    have hle : S.g (φ.symm x) (e.symmL ℝ (φ.symm x) v₀) (e.symmL ℝ (φ.symm x) v₀) ≤ 0 := hv₀_le
    linarith
  have hv₀_null : S.metricInCoord q x v₀ v₀ = 0 := by
    refine le_antisymm hv₀_le ?_
    by_contra hlt; push Not at hlt; exact hv₀_not_tl ⟨hlt, hv₀_Tlt⟩
  -- Radial velocity `w₁ := (W.Φ 1 (x, v₀)).2` at `α t₀` is future null; `w₂ := (W.Φ t₀ (y, log y
  -- z)).2` is future causal.
  have hgeo_x := W.isGeodesicVelocityCurveOn_radialGeoVel hx (hα_mem t₀ ht₀_Icc)
  have hz₀ : (x, v₀) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel :=
    ⟨W.eucBall_subset hx, W.log_mem_ball x (α t₀) hx (hα_mem t₀ ht₀_Icc)⟩
  have hu0_null : S.IsFutureNull (W.radialGeoVel x (α t₀) 0).proj (W.radialGeoVel x (α t₀) 0).snd :=
    by
    have hu0 : W.radialGeoVel x (α t₀) 0 = ⟨φ.symm x, e.symmL ℝ (φ.symm x) v₀⟩ := by
      dsimp only [radialGeoVel, v₀]; rw [W.Φ_zero _ hz₀]
    rw [hu0]
    have hT_eq : e.symmL ℝ (φ.symm x)
        (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) =
        S.timeOrientation (φ.symm x) := by
      rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
      exact e.symm_apply_apply_mk hxbase _
    exact ⟨⟨hv₀_symm_ne, hv₀_null⟩, by rw [← hT_eq]; exact hv₀_Tlt⟩
  have hu1_null : S.IsFutureNull (φ.symm (α t₀)) (e.symmL ℝ (φ.symm (α t₀)) (W.Φ 1 (x, v₀)).2) := by
    have h := S.isFutureNull_of_isGeodesicVelocityCurveOn zero_lt_one hgeo_x hu0_null
      ⟨zero_le_one, le_rfl⟩
    have h1 : W.radialGeoVel x (α t₀) 1 =
        ⟨φ.symm (α t₀), e.symmL ℝ (φ.symm (α t₀)) (W.Φ 1 (x, v₀)).2⟩ := by
      dsimp only [radialGeoVel, v₀]; rw [W.exp_log x (α t₀) hx (hα_mem t₀ ht₀_Icc)]
    rwa [h1] at h
  have hQ_hd : HasDerivAt (fun t ↦ W.quad x (α t))
      (2 * S.metricInCoord q (α t₀) (W.Φ 1 (x, v₀)).2 (W.Φ t₀ (y, W.log y z)).2) t₀ := by
    have hα_d : HasDerivAt α (W.Φ t₀ (y, W.log y z)).2 t₀ :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t₀
        (W.Φ_ode t₀ ⟨by linarith [ht₀_Icc.1], by linarith [ht₀_Icc.2]⟩ _ hz_yz).2
    exact ((W.hasFDerivAt_quad hx (hα_mem t₀ ht₀_Icc)).comp_hasDerivAt t₀ hα_d).congr_deriv
      (by simp [v₀])
  have hderiv_nonneg : 0 ≤ 2 * S.metricInCoord q (α t₀) (W.Φ 1 (x, v₀)).2
      (W.Φ t₀ (y, W.log y z)).2 := by
    have hsub : Ico (0 : ℝ) t₀ ⊆ Ico 0 t₀ \ {t₀} := fun r hr ↦ ⟨hr, hr.2.ne⟩
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp (hQ_hd.hasDerivWithinAt (s := Ico 0 t₀)))
    refine ge_of_tendsto (htend.mono_left (nhdsWithin_mono t₀ hsub))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have hQneg : W.quad x (α t) < 0 := (htl_before t ht).1
    rw [slope_def_field, show W.quad x (α t₀) = 0 from hv₀_null, sub_zero]
    exact div_nonneg_of_nonpos hQneg.le (sub_neg.mpr ht.2).le
  have hfc2 := hvel_fc t₀ ht₀_Icc
  have hu1_fc : S.IsFutureCausal (φ.symm (α t₀)) (e.symmL ℝ (φ.symm (α t₀)) (W.Φ 1 (x, v₀)).2) :=
    ⟨⟨hu1_null.1.1, hu1_null.1.2.le⟩, hu1_null.2⟩
  have hle0 := S.g_futureCausal_le_zero hu1_fc hfc2
  have hG0 : S.g (φ.symm (α t₀)) (e.symmL ℝ (φ.symm (α t₀)) (W.Φ 1 (x, v₀)).2)
      (e.symmL ℝ (φ.symm (α t₀)) (W.Φ t₀ (y, W.log y z)).2) = 0 := by
    have hge0 : 0 ≤ S.g (φ.symm (α t₀)) (e.symmL ℝ (φ.symm (α t₀)) (W.Φ 1 (x, v₀)).2)
        (e.symmL ℝ (φ.symm (α t₀)) (W.Φ t₀ (y, W.log y z)).2) := by
      have : 0 ≤ 2 * S.g (φ.symm (α t₀)) (e.symmL ℝ (φ.symm (α t₀)) (W.Φ 1 (x, v₀)).2)
          (e.symmL ℝ (φ.symm (α t₀)) (W.Φ t₀ (y, W.log y z)).2) := hderiv_nonneg
      linarith
    exact le_antisymm hle0 hge0
  obtain ⟨_, c, hcpos, hc_eq⟩ := (S.g_futureCausal_eq_zero_iff hu1_fc hfc2).mp hG0
  -- Compare `u₁(s) := W.radialGeoVel x (α t₀) (1 + c * (s - t₀))` with
  -- `u₂(s) := W.radialGeoVel y z s`, which match at `s = t₀`: `c * t₀ ≤ 1` forces `log x y` null
  -- (contradicting `hxy`), while `c * t₀ > 1` puts `x` on `u₂` at `s_* = t₀ - 1/c ∈ (0, t₀)`.
  have h_u1 : S.IsGeodesicVelocityCurveOn
      (fun s ↦ (⟨(W.radialGeoVel x (α t₀) (c * s + (1 - c * t₀))).proj,
        c • (W.radialGeoVel x (α t₀) (c * s + (1 - c * t₀))).snd⟩ : TangentBundle I M))
      ((fun s ↦ c * s + (1 - c * t₀)) ⁻¹' Icc 0 1) :=
    S.isGeodesicVelocityCurveOn_comp_affine hgeo_x c (1 - c * t₀)
  set a₀ : ℝ := max 0 (t₀ - 1 / c)
  have ha₀_lt : a₀ < t₀ := max_lt ht₀_pos (by have : 0 < 1 / c := one_div_pos.mpr hcpos; linarith)
  have ha₀_sub1 : Icc a₀ t₀ ⊆ (fun s ↦ c * s + (1 - c * t₀)) ⁻¹' Icc 0 1 := by
    intro s hs
    have h1 : t₀ - 1 / c ≤ s := (le_max_right 0 _).trans hs.1
    refine ⟨?_, ?_⟩
    · have : 1 ≤ c * (t₀ - s) + 1 := by nlinarith [hs.2]
      have hmul : c * (t₀ - 1 / c) ≤ c * s := mul_le_mul_of_nonneg_left h1 hcpos.le
      have hct : c * (t₀ - 1 / c) = c * t₀ - 1 := by field_simp [hcpos.ne']
      linarith
    · nlinarith [hs.2]
  have ha₀_sub2 : Icc a₀ t₀ ⊆ Icc 0 1 := Icc_subset_Icc (le_max_left 0 _) ht₀_Icc.2
  have hmatch_t₀ : (⟨(W.radialGeoVel x (α t₀) (c * t₀ + (1 - c * t₀))).proj,
      c • (W.radialGeoVel x (α t₀) (c * t₀ + (1 - c * t₀))).snd⟩ : TangentBundle I M) =
      W.radialGeoVel y z t₀ := by
    have harg : c * t₀ + (1 - c * t₀) = 1 := by ring
    rw [harg]
    change (⟨(W.radialGeoVel x (α t₀) 1).proj, c • (W.radialGeoVel x (α t₀) 1).snd⟩ :
      TangentBundle I M) = ⟨φ.symm (α t₀), e.symmL ℝ (φ.symm (α t₀)) (W.Φ t₀ (y, W.log y z)).2⟩
    have h3 : W.radialGeoVel x (α t₀) 1 =
        ⟨φ.symm (α t₀), e.symmL ℝ (φ.symm (α t₀)) (W.Φ 1 (x, v₀)).2⟩ := by
      dsimp only [radialGeoVel, v₀]; rw [W.exp_log x (α t₀) hx (hα_mem t₀ ht₀_Icc)]
    rw [h3]
    exact TotalSpace.ext rfl (heq_of_eq hc_eq.symm)
  have hEq_geo := S.isGeodesicVelocityCurveOn_unique isPreconnected_Icc (uniqueDiffOn_Icc ha₀_lt)
    (h_u1.mono ha₀_sub1) (hgeo_yz.mono ha₀_sub2) ⟨ha₀_lt.le, le_rfl⟩ hmatch_t₀
  have hEq_a₀ := congrArg TotalSpace.proj (hEq_geo ⟨le_rfl, ha₀_lt.le⟩)
  dsimp only at hEq_a₀
  by_cases hcase : 0 ≤ t₀ - 1 / c
  · have ha₀_eq : a₀ = t₀ - 1 / c := max_eq_right hcase
    have harg : c * a₀ + (1 - c * t₀) = 0 := by rw [ha₀_eq]; field_simp [hcpos.ne']; ring
    rw [harg] at hEq_a₀
    have hleft : (W.radialGeoVel x (α t₀) 0).proj = φ.symm x := by
      dsimp only [radialGeoVel, v₀]; rw [W.Φ_zero _ hz₀]
    have hright : (W.radialGeoVel y z a₀).proj = φ.symm (α a₀) := rfl
    rw [hleft, hright] at hEq_a₀
    have hα_x : x = α a₀ := by
      have h := congrArg φ hEq_a₀
      rwa [φ.right_inv (W.coordSet_subset_target hx),
        φ.right_inv (W.coordSet_subset_target (hα_mem a₀ (ha₀_sub2 ⟨le_rfl, ha₀_lt.le⟩)))] at h
    have hℓa := hℓ_α a₀ (ha₀_sub2 ⟨le_rfl, ha₀_lt.le⟩)
    rw [← hα_x] at hℓa
    linarith [hℓ_xy, hℓa]
  · push Not at hcase
    have ha₀_eq : a₀ = 0 := max_eq_left hcase.le
    rw [ha₀_eq, mul_zero, zero_add] at hEq_a₀
    set s₀ : ℝ := 1 - c * t₀
    have hs₀_mem : s₀ ∈ Icc (0 : ℝ) 1 := by
      have h1 : t₀ < 1 / c := by linarith
      have h2 : c * t₀ < 1 := by linarith [(lt_div_iff₀ hcpos).mp h1]
      exact ⟨by linarith, by nlinarith⟩
    have hright : (W.radialGeoVel y z 0).proj = φ.symm y := by
      dsimp only [radialGeoVel]; rw [W.Φ_zero _ hz_yz]
    rw [hright] at hEq_a₀
    have hy_eq : (W.Φ s₀ (x, v₀)).1 = y := by
      have h := congrArg φ hEq_a₀
      have hxt := (W.Φ_ode s₀ ⟨by linarith [hs₀_mem.1], by linarith [hs₀_mem.2]⟩ _ hz₀).1
      dsimp only [radialGeoVel, v₀] at h
      rw [φ.right_inv hxt, φ.right_inv (W.coordSet_subset_target hy)] at h
      exact h
    have hsc := (W.Φ_scale x (W.eucBall_subset hx) v₀ hz₀.2 s₀ hs₀_mem 1 ⟨zero_le_one, le_rfl⟩).1
    rw [mul_one, hy_eq] at hsc
    have hsv_ball : s₀ • v₀ ∈ ball (0 : E) W.δVel := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs₀_mem.1]
      have hv_lt : ‖v₀‖ < W.δVel := mem_ball_zero_iff.mp hz₀.2
      nlinarith [hs₀_mem.2, norm_nonneg v₀]
    have hlog_eq : W.log x y = s₀ • v₀ := by
      have h := W.log_exp x (s₀ • v₀) hx hsv_ball (by rwa [hsc])
      rwa [hsc] at h
    have hQ_xy : S.metricInCoord q x (W.log x y) (W.log x y) = 0 := by
      rw [hlog_eq]; simp [map_smul, smul_apply, hv₀_null]
    linarith [hxy.1]

/-- **Local Push-Up (causal then timelike):** in `W.coordSet`, if `W.log x y` is future causal
(or zero) and `W.log y z` is future timelike, then `φ.symm x ≪ φ.symm z`. -/
theorem chronologicallyPrecedes_of_causal_timelike [T2Space M] [I.Boundaryless] {x y z : E}
    (hx : x ∈ W.coordSet) (hy : y ∈ W.coordSet) (hz : z ∈ W.coordSet)
    (hxy : W.IsCoordFutureCausalOrZero x (W.log x y))
    (hyz : W.IsCoordFutureTimelike y (W.log y z)) :
    S.ChronologicallyPrecedes ((extChartAt I q).symm x) ((extChartAt I q).symm z) := by
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  by_cases hxy0 : W.log x y = 0
  · have heq : x = y := by
      have h1 := W.exp_log x y hx hy
      rw [hxy0] at h1
      have h2 : (W.Φ 1 (x, 0)).1 = x := by
        have hs := (W.Φ_scale x (W.eucBall_subset hx) 0 (mem_ball_self W.hδVel) 0
          ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
        simpa [W.Φ_zero (x, 0) ⟨W.eucBall_subset hx, mem_ball_self W.hδVel⟩] using hs
      exact h2.symm.trans h1
    rw [heq]; exact W.chronologicallyPrecedes_of_log_futureTimelike hy hz hyz
  have hxbase : φ.symm x ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using
      φ.map_target (W.coordSet_subset_target hx)
  have hxy_symm_ne : e.symmL ℝ (φ.symm x) (W.log x y) ≠ 0 := by
    intro h0
    have h1 := congrArg (e.continuousLinearMapAt ℝ (φ.symm x)) h0
    rw [map_zero, Trivialization.symmL_apply e hxbase,
      e.continuousLinearMapAt_apply_of_mem ℝ hxbase, e.apply_mk_symm hxbase] at h1
    exact hxy0 h1
  have hxy_Tlt : S.metricInCoord q x (W.log x y)
      (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) < 0 := by
    refine lt_of_le_of_ne hxy.2 fun heq0 ↦ ?_
    have hT_eq : e.symmL ℝ (φ.symm x)
        (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) =
        S.timeOrientation (φ.symm x) := by
      rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
      exact e.symm_apply_apply_mk hxbase _
    have horth : S.g (φ.symm x) (S.timeOrientation (φ.symm x))
        (e.symmL ℝ (φ.symm x) (W.log x y)) = 0 := by rw [S.symm, ← hT_eq]; exact heq0
    have hpos := S.posDef_orthogonal_of_timelike (S.timeOrientation_timelike (φ.symm x))
      horth hxy_symm_ne
    have hle : S.g (φ.symm x) (e.symmL ℝ (φ.symm x) (W.log x y))
        (e.symmL ℝ (φ.symm x) (W.log x y)) ≤ 0 := hxy.1
    linarith
  rcases lt_or_eq_of_le hxy.1 with hlt | hnull
  · exact (W.chronologicallyPrecedes_of_log_futureTimelike hx hy ⟨hlt, hxy_Tlt⟩).trans
      (W.chronologicallyPrecedes_of_log_futureTimelike hy hz hyz)
  · -- `W.log x y` is future null: move a tiny step `t ∈ (0, 1)` along the future timelike geodesic
    -- `y → z`.
    let α₂ : ℝ → E := fun t ↦ (W.Φ t (y, W.log y z)).1
    have hz_yz : (y, W.log y z) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel :=
      ⟨W.eucBall_subset hy, W.log_mem_ball y z hy hz⟩
    have hα₂0 : α₂ 0 = y := congrArg Prod.fst (W.Φ_zero _ hz_yz)
    have hα₂_d0 : HasDerivAt α₂ (W.log y z) (0 : ℝ) := by
      have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (W.Φ_ode 0 ⟨by norm_num, by norm_num⟩ _ hz_yz).2
      have h0 : (W.Φ 0 (y, W.log y z)).2 = W.log y z := congrArg Prod.snd (W.Φ_zero _ hz_yz)
      exact h.congr_deriv (by exact h0)
    have hQ_d0 : HasDerivAt (fun t ↦ W.quad x (α₂ t))
        (2 * S.metricInCoord q y (W.Φ 1 (x, W.log x y)).2 (W.log y z)) (0 : ℝ) := by
      have hq0 : HasFDerivAt (W.quad x)
          ((2 : ℝ) • S.metricInCoord q y (W.Φ 1 (x, W.log x y)).2) (α₂ 0) := by
        rw [hα₂0]; exact W.hasFDerivAt_quad hx hy
      have h := hq0.comp_hasDerivAt (0 : ℝ) hα₂_d0
      exact h.congr_deriv (by simp)
    have hgeo_xy := W.isGeodesicVelocityCurveOn_radialGeoVel hx hy
    have hz_xy : (x, W.log x y) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel :=
      ⟨W.eucBall_subset hx, W.log_mem_ball x y hx hy⟩
    have hu0_null : S.IsFutureNull (W.radialGeoVel x y 0).proj (W.radialGeoVel x y 0).snd := by
      have hu0 : W.radialGeoVel x y 0 = ⟨φ.symm x, e.symmL ℝ (φ.symm x) (W.log x y)⟩ := by
        dsimp only [radialGeoVel]; rw [W.Φ_zero _ hz_xy]
      rw [hu0]
      have hT_eq : e.symmL ℝ (φ.symm x)
          (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) =
          S.timeOrientation (φ.symm x) := by
        rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
        exact e.symm_apply_apply_mk hxbase _
      exact ⟨⟨hxy_symm_ne, hnull⟩, by rw [← hT_eq]; exact hxy_Tlt⟩
    have hu1_null : S.IsFutureNull (φ.symm y) (e.symmL ℝ (φ.symm y) (W.Φ 1 (x, W.log x y)).2) := by
      have h := S.isFutureNull_of_isGeodesicVelocityCurveOn zero_lt_one hgeo_xy hu0_null
        ⟨zero_le_one, le_rfl⟩
      have h1 : W.radialGeoVel x y 1 = ⟨φ.symm y, e.symmL ℝ (φ.symm y) (W.Φ 1 (x, W.log x y)).2⟩ :=
        by
        dsimp only [radialGeoVel]; rw [W.exp_log x y hx hy]
      rwa [h1] at h
    have hderiv_neg : 2 * S.metricInCoord q y (W.Φ 1 (x, W.log x y)).2 (W.log y z) < 0 := by
      have htl_yz := (W.isCoordFutureTimelike_iff hy _).mp hyz
      have hneg :=
        S.g_futureTimelike_futureCausal_neg htl_yz ⟨⟨hu1_null.1.1, hu1_null.1.2.le⟩, hu1_null.2⟩
      rw [S.symm] at hneg
      have hneg' : S.metricInCoord q y (W.Φ 1 (x, W.log x y)).2 (W.log y z) < 0 := hneg
      linarith
    have hQ_ev : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] 0, W.quad x (α₂ t) < 0 := by
      have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hQ_d0.hasDerivWithinAt).mono_left
        (nhdsWithin_mono 0 fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ⟨mem_univ t, ht.1.ne'⟩)
      filter_upwards [htend.eventually (gt_mem_nhds hderiv_neg),
        self_mem_nhdsWithin] with t ht htIoo
      rw [slope_def_field, hα₂0, show W.quad x y = 0 from hnull, sub_zero, sub_zero,
        div_lt_iff₀ htIoo.1, zero_mul] at ht
      exact ht
    have hT_ev : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] 0, S.metricInCoord q x (W.log x (α₂ t))
        (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) < 0 := by
      have hlog_c : ContinuousAt (W.log x) (α₂ 0) := by
        rw [hα₂0]
        exact ((W.log_contDiff.comp (contDiffOn_const.prodMk contDiffOn_id)
          (fun u hu ↦ ⟨hx, hu⟩)).contDiffAt (W.isOpen_coordSet.mem_nhds hy)).continuousAt
      have hT_c : Continuous (fun v : E ↦ S.metricInCoord q x v
          (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x)))) :=
        (S.metricInCoord q x).continuous.clm_apply continuous_const
      have hc : ContinuousAt (fun t ↦ S.metricInCoord q x (W.log x (α₂ t))
          (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x)))) 0 :=
        (hT_c.continuousAt.comp hlog_c).comp hα₂_d0.continuousAt
      have hgt : {r : ℝ | r < 0} ∈
          𝓝 (S.metricInCoord q x (W.log x (α₂ 0))
            (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x)))) := by
        rw [hα₂0]; exact gt_mem_nhds hxy_Tlt
      exact (hc.eventually hgt).filter_mono nhdsWithin_le_nhds
    have : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have hall_ev : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ),
        t ∈ Ioo (0 : ℝ) 1 ∧ W.quad x (α₂ t) < 0 ∧
        S.metricInCoord q x (W.log x (α₂ t))
          (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) < 0 := by
      filter_upwards [self_mem_nhdsWithin, hQ_ev, hT_ev] with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨t, htIoo, htQ, htT⟩ := hall_ev.exists
    have h1 : S.ChronologicallyPrecedes (φ.symm x) (φ.symm (α₂ t)) :=
      W.chronologicallyPrecedes_of_log_futureTimelike hx
        (W.convex_geo y z hy hz t ⟨htIoo.1.le, htIoo.2.le⟩) ⟨htQ, htT⟩
    have h2 : S.ChronologicallyPrecedes (φ.symm (α₂ t)) (φ.symm z) := by
      have hgeo_yz := W.isGeodesicVelocityCurveOn_radialGeoVel hy hz
      have ha_tl : S.IsFutureTimelike (W.radialGeoVel y z 0).proj (W.radialGeoVel y z 0).snd := by
        have hu0 : W.radialGeoVel y z 0 = ⟨φ.symm y, e.symmL ℝ (φ.symm y) (W.log y z)⟩ := by
          dsimp only [radialGeoVel]; rw [W.Φ_zero _ hz_yz]
        rw [hu0]; exact (W.isCoordFutureTimelike_iff hy _).mp hyz
      refine ⟨fun r ↦ (W.radialGeoVel y z r).proj, t, 1, rfl,
        by dsimp only [radialGeoVel]; rw [W.exp_log y z hy hz], htIoo.2,
        ((S.contMDiffOn_proj_of_isGeodesicVelocityCurveOn zero_lt_one hgeo_yz).mono
          (Icc_subset_Icc_left htIoo.1.le)).continuousOn,
        ∅, by simp, fun c d hc hcd hd _ ↦ ?_⟩
      have hsub01 : Icc c d ⊆ Icc (0 : ℝ) 1 :=
        (Icc_subset_Icc hc hd).trans (Icc_subset_Icc_left htIoo.1.le)
      refine ⟨(S.contMDiffOn_proj_of_isGeodesicVelocityCurveOn zero_lt_one hgeo_yz).mono hsub01,
        fun r hr ↦ ?_⟩
      have hmf : mfderivWithin 𝓘(ℝ, ℝ) I (fun s ↦ (W.radialGeoVel y z s).proj) (Icc c d) r (1 : ℝ) =
          (W.radialGeoVel y z r).snd := by
        rw [((hgeo_yz.hasMFDerivWithinAt_proj r (hsub01 hr)).mono hsub01).mfderivWithin
          (uniqueDiffOn_Icc hcd r hr).uniqueMDiffWithinAt]
        exact one_smul ℝ _
      rw [hmf]
      exact S.isFutureTimelike_of_isGeodesicVelocityCurveOn zero_lt_one hgeo_yz ha_tl (hsub01 hr)
    exact h1.trans h2

/-- **Corner Push-Up in a Whitehead neighborhood.**
If `u₁` (on `[-ε, 0]`) and `u₂` (on `[0, ε]`) are future null geodesic velocity curves meeting at
`m = (u₁ 0).proj = (u₂ 0).proj` whose velocities at `0` are NOT positively proportional, then
there exist `δ₁, δ₂ ∈ (0, ε]` such that `(u₁ (-δ₁)).proj ≪ (u₂ δ₂).proj`. -/
theorem corner_pushUp [T2Space M] [I.Boundaryless] {S : Spacetime I M}
    {u₁ u₂ : ℝ → TangentBundle I M} {ε : ℝ} (hε : 0 < ε)
    (hu₁ : S.IsGeodesicVelocityCurveOn u₁ (Icc (-ε) 0))
    (hu₂ : S.IsGeodesicVelocityCurveOn u₂ (Icc 0 ε))
    (hm : (u₁ 0).proj = (u₂ 0).proj)
    (hn₁ : S.IsFutureNull (u₁ 0).proj (u₁ 0).snd)
    (hn₂ : S.IsFutureNull (u₂ 0).proj (u₂ 0).snd)
    (hnotprop : ¬ ∃ c : ℝ, 0 < c ∧ (u₂ 0).snd = c • (hm ▸ (u₁ 0).snd))
    (W : S.WhiteheadNbhd (u₂ 0).proj) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ ≤ ε ∧ 0 < δ₂ ∧ δ₂ ≤ ε ∧
      S.ChronologicallyPrecedes (u₁ (-δ₁)).proj (u₂ δ₂).proj := by
  set m := (u₂ 0).proj
  set φ := extChartAt I m
  set e := trivializationAt E (TangentSpace I) m
  have hcont₁ : ContinuousOn (fun t ↦ (u₁ t).proj) (Icc (-ε) 0) :=
    (S.contMDiffOn_proj_of_isGeodesicVelocityCurveOn (by linarith : -ε < 0) hu₁).continuousOn
  have hcont₂ : ContinuousOn (fun t ↦ (u₂ t).proj) (Icc 0 ε) :=
    (S.contMDiffOn_proj_of_isGeodesicVelocityCurveOn hε hu₂).continuousOn
  have hm_mem : m ∈ W.set := W.center_mem_set
  have h1_nhds : (fun t ↦ (u₁ t).proj) ⁻¹' W.set ∈ 𝓝[Icc (-ε) 0] 0 :=
    (hcont₁ 0 ⟨by linarith,
      le_rfl⟩).preimage_mem_nhdsWithin (by rw [hm]; exact W.isOpen_set.mem_nhds hm_mem)
  have h2_nhds : (fun t ↦ (u₂ t).proj) ⁻¹' W.set ∈ 𝓝[Icc 0 ε] 0 :=
    (hcont₂ 0 ⟨le_rfl, hε.le⟩).preimage_mem_nhdsWithin (W.isOpen_set.mem_nhds hm_mem)
  rw [Metric.mem_nhdsWithin_iff] at h1_nhds h2_nhds
  obtain ⟨r₁, hr₁, hr₁sub⟩ := h1_nhds
  obtain ⟨r₂, hr₂, hr₂sub⟩ := h2_nhds
  -- Pick `δ₀ ∈ (0, min ε (min (r₁/2) (r₂/2)))` small enough that `-δ₀` puts `u₁` inside `W.set`
  -- AND `δ₀ • v₁ ∈ ball 0 W.δVel`.
  set v₁ : E := e.continuousLinearMapAt ℝ m (hm ▸ (u₁ 0).snd)
  set v₂ : E := e.continuousLinearMapAt ℝ m (u₂ 0).snd
  set δ₀ : ℝ := min (ε / 2) (min (r₁ / 2) (min (r₂ / 2) (W.δVel / (2 * (‖v₁‖ + 1)))))
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε)
    (lt_min (half_pos hr₁) (lt_min (half_pos hr₂)
      (div_pos W.hδVel (mul_pos two_pos (by linarith [norm_nonneg v₁])))))
  have h1_mem : ∀ t ∈ Icc (-δ₀) 0, (u₁ t).proj ∈ W.set := fun t ht ↦ by
    apply hr₁sub
    refine ⟨?_,
      ⟨by linarith [ht.1,
      min_le_left (ε / 2) (min (r₁ / 2) (min (r₂ / 2) (W.δVel / (2 * (‖v₁‖ + 1)))))], ht.2⟩⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos ht.2]
    have hle : δ₀ ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [ht.1]
  have h2_mem : ∀ t ∈ Icc 0 δ₀, (u₂ t).proj ∈ W.set := fun t ht ↦ by
    apply hr₂sub
    refine ⟨?_,
      ⟨ht.1,
      by linarith [ht.2,
      min_le_left (ε / 2) (min (r₁ / 2) (min (r₂ / 2) (W.δVel / (2 * (‖v₁‖ + 1)))))]⟩⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have hle : δ₀ ≤ r₂ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [ht.2]
  have hu₁_cont := hu₁.continuousOn (uniqueDiffOn_Icc (by linarith : -ε < 0))
  have hv₁_cont : ContinuousWithinAt
      (fun t ↦ e.continuousLinearMapAt ℝ (u₁ t).proj (u₁ t).snd) (Icc (-δ₀) 0) 0 := by
    have hs0 : u₁ 0 ∈ e.source := by
      rw [e.source_eq]; change (u₁ 0).proj ∈ e.baseSet; rw [hm]
      exact FiberBundle.mem_baseSet_trivializationAt' m
    have hδ₀_le_ε : δ₀ ≤ ε / 2 := min_le_left _ _
    have hsec : ContinuousWithinAt (fun t ↦ (e (u₁ t)).2) (Icc (-δ₀) 0) 0 :=
      (continuous_snd.continuousAt.comp
        (e.continuousOn.continuousAt (e.open_source.mem_nhds hs0))).comp_continuousWithinAt
        ((hu₁_cont 0 ⟨by linarith, le_rfl⟩).mono (Icc_subset_Icc_left (by linarith)))
    refine hsec.congr ?_ ?_
    · intro t ht
      have hbase : (u₁ t).proj ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet] using (W.mem_set_iff.mp (h1_mem t ht)).1
      exact e.continuousLinearMapAt_apply_of_mem ℝ hbase (u₁ t).snd
    · have hmbase : (u₁ 0).proj ∈ e.baseSet := by
        rw [hm]; exact FiberBundle.mem_baseSet_trivializationAt' m
      exact e.continuousLinearMapAt_apply_of_mem ℝ hmbase (u₁ 0).snd
  have hprod_cont : ContinuousWithinAt
      (fun t ↦ (-t) • e.continuousLinearMapAt ℝ (u₁ t).proj (u₁ t).snd) (Icc (-δ₀) 0) 0 :=
    (continuous_neg.continuousWithinAt).smul hv₁_cont
  have hmem_ball : {t : ℝ | (-t) • e.continuousLinearMapAt ℝ (u₁ t).proj (u₁ t).snd ∈
      ball (0 : E) W.δVel} ∈ 𝓝[Icc (-δ₀) 0] 0 := by
    have hb : ball (0 : E) W.δVel ∈
      𝓝 ((-0 : ℝ) • e.continuousLinearMapAt ℝ (u₁ 0).proj (u₁ 0).snd) := by
      rw [neg_zero, zero_smul]; exact isOpen_ball.mem_nhds (mem_ball_self W.hδVel)
    exact hprod_cont.eventually hb
  rw [Metric.mem_nhdsWithin_iff] at hmem_ball
  obtain ⟨r₃, hr₃, hr₃sub⟩ := hmem_ball
  set δ₁ : ℝ := min δ₀ (r₃ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (half_pos hr₃)
  have hδ₁_le : δ₁ ≤ δ₀ := min_le_left _ _
  set x : E := φ (u₁ (-δ₁)).proj
  set y₀ : E := φ m
  have hx : x ∈ W.coordSet := (W.mem_set_iff.mp (h1_mem (-δ₁) ⟨by linarith, by linarith⟩)).2
  have hy₀ : y₀ ∈ W.coordSet := W.center_mem_coordSet
  set v_init : E := δ₁ • e.continuousLinearMapAt ℝ (u₁ (-δ₁)).proj (u₁ (-δ₁)).snd
  have hv_init_ball : v_init ∈ ball (0 : E) W.δVel := by
    have hball : (-δ₁ : ℝ) ∈ ball (0 : ℝ) r₃ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos (by linarith : -δ₁ ≤ 0)]
      linarith [min_le_right δ₀ (r₃ / 2)]
    have h : (-(-δ₁ : ℝ)) • e.continuousLinearMapAt ℝ (u₁ (-δ₁)).proj (u₁ (-δ₁)).snd ∈
        ball (0 : E) W.δVel := hr₃sub ⟨hball, ⟨by linarith, by linarith⟩⟩
    simpa [v_init] using h
  -- Identify `W.log x y₀ = v_init` AND `(W.Φ 1 (x, W.log x y₀)).2 = δ₁ • v₁` by uniqueness of
  -- geodesics.
  have hgeo_scaled : S.IsGeodesicVelocityCurveOn
      (fun r ↦ (⟨(u₁ (δ₁ * r + (-δ₁))).proj, δ₁ • (u₁ (δ₁ * r + (-δ₁))).snd⟩ : TangentBundle I M))
      (Icc 0 1) := by
    have h1 := S.isGeodesicVelocityCurveOn_comp_affine hu₁ δ₁ (-δ₁)
    refine h1.mono fun r hr ↦ ⟨?_, ?_⟩
    · have hle : δ₁ ≤ ε / 2 := hδ₁_le.trans (min_le_left _ _)
      nlinarith [hr.1]
    · nlinarith [hr.2]
  have hgeo_Φ : S.IsGeodesicVelocityCurveOn
      (fun r ↦ (⟨φ.symm (W.Φ r (x, v_init)).1, e.symmL ℝ (φ.symm (W.Φ r (x, v_init)).1)
        (W.Φ r (x, v_init)).2⟩ : TangentBundle I M)) (Icc 0 1) := by
    have hz : (x, v_init) ∈ ball (φ m) W.rBall ×ˢ ball (0 : E) W.δVel :=
      ⟨W.eucBall_subset hx, hv_init_ball⟩
    have hsrc : ∀ r ∈ Icc (0 : ℝ) 1, (φ.symm (W.Φ r (x, v_init)).1) ∈ (chartAt H m).source :=
      fun r hr ↦ by
      simpa [φ,
        extChartAt_source] using φ.map_target (W.Φ_ode r ⟨by linarith [hr.1],
        by linarith [hr.2]⟩ _ hz).1
    rw [S.isGeodesicVelocityCurveOn_iff_coord (uniqueDiffOn_Icc zero_lt_one) hsrc]
    have hα_eq : ∀ r ∈ Icc (0 : ℝ) 1, φ (φ.symm (W.Φ r (x, v_init)).1) = (W.Φ r (x, v_init)).1 :=
      fun r hr ↦ φ.right_inv (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz).1
    have hv_eq : ∀ r ∈ Icc (0 : ℝ) 1,
        e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (x, v_init)).1)
          (e.symmL ℝ (φ.symm (W.Φ r (x, v_init)).1) (W.Φ r (x, v_init)).2) =
        (W.Φ r (x, v_init)).2 := fun r hr ↦ by
      have hbase : φ.symm (W.Φ r (x, v_init)).1 ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc r hr
      dsimp only [e] at hbase ⊢
      rw [Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) m) hbase,
        (trivializationAt E (TangentSpace I) m).continuousLinearMapAt_apply_of_mem ℝ hbase,
        (trivializationAt E (TangentSpace I) m).apply_mk_symm hbase]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · exact (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r
        (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz).2).hasDerivWithinAt.congr
        (fun s hs ↦ hα_eq s hs) (hα_eq r hr)).congr_deriv (hv_eq r hr).symm
    · refine (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt r
        (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz).2).hasDerivWithinAt.congr
        (fun s hs ↦ hv_eq s hs) (hv_eq r hr)).congr_deriv ?_
      change -S.christoffel m (W.Φ r (x, v_init)).1 (W.Φ r (x, v_init)).2 (W.Φ r (x, v_init)).2 =
        -S.christoffel m (φ (φ.symm (W.Φ r (x, v_init)).1))
          (e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (x, v_init)).1)
            (e.symmL ℝ (φ.symm (W.Φ r (x, v_init)).1) (W.Φ r (x, v_init)).2))
          (e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (x, v_init)).1)
            (e.symmL ℝ (φ.symm (W.Φ r (x, v_init)).1) (W.Φ r (x, v_init)).2))
      rw [hα_eq r hr, hv_eq r hr]
  have hmatch0 : (⟨φ.symm (W.Φ 0 (x, v_init)).1, e.symmL ℝ (φ.symm (W.Φ 0 (x, v_init)).1)
      (W.Φ 0 (x, v_init)).2⟩ : TangentBundle I M) =
      ⟨(u₁ (δ₁ * 0 + (-δ₁))).proj, δ₁ • (u₁ (δ₁ * 0 + (-δ₁))).snd⟩ := by
    have hz : (x, v_init) ∈ ball (φ m) W.rBall ×ˢ ball (0 : E) W.δVel :=
      ⟨W.eucBall_subset hx, hv_init_ball⟩
    rw [W.Φ_zero _ hz, mul_zero, zero_add]
    have hsrc : (u₁ (-δ₁)).proj ∈ (chartAt H m).source :=
      (W.mem_set_iff.mp (h1_mem (-δ₁) ⟨by linarith, by linarith⟩)).1
    have hbase : (u₁ (-δ₁)).proj ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc
    have hinv : φ.symm x = (u₁ (-δ₁)).proj :=
      φ.left_inv (by simpa [φ, extChartAt_source] using hsrc)
    have hs1 : (⟨φ.symm x, e.symmL ℝ (φ.symm x) v_init⟩ : TangentBundle I M) ∈ e.source := by
      rw [e.source_eq]; change φ.symm x ∈ e.baseSet; rw [hinv]; exact hbase
    have hs2 : (⟨(u₁ (-δ₁)).proj, δ₁ • (u₁ (-δ₁)).snd⟩ : TangentBundle I M) ∈ e.source := by
      simpa [e.source_eq] using hbase
    apply e.injOn hs1 hs2
    change e ⟨φ.symm x, e.symmL ℝ (φ.symm x) v_init⟩ = e ⟨(u₁ (-δ₁)).proj, δ₁ • (u₁ (-δ₁)).snd⟩
    rw [← e.mk_proj_snd hs1, ← e.mk_proj_snd hs2]
    refine Prod.ext hinv ?_
    have hbase' : φ.symm x ∈ e.baseSet := by rw [hinv]; exact hbase
    rw [Trivialization.symmL_apply e hbase', e.apply_mk_symm hbase']
    dsimp only [v_init]
    rw [← map_smul, e.continuousLinearMapAt_apply_of_mem ℝ hbase]
  have hEq1 := S.isGeodesicVelocityCurveOn_unique isPreconnected_Icc (uniqueDiffOn_Icc zero_lt_one)
    hgeo_Φ hgeo_scaled ⟨le_rfl, zero_le_one⟩ hmatch0 ⟨zero_le_one, le_rfl⟩
  dsimp only at hEq1
  have harg1 : δ₁ * 1 + (-δ₁) = 0 := by ring
  rw [harg1] at hEq1
  have hΦ1_fst : (W.Φ 1 (x, v_init)).1 = y₀ := by
    have hp := congrArg (fun p : TangentBundle I M ↦ φ p.proj) hEq1
    have hxt := (W.Φ_ode 1 ⟨by norm_num, by norm_num⟩ (x, v_init)
      ⟨W.eucBall_subset hx, hv_init_ball⟩).1
    simpa [y₀, φ.right_inv hxt, hm] using hp
  have hlog_eq : W.log x y₀ = v_init := by
    have h := W.log_exp x v_init hx hv_init_ball (by rwa [hΦ1_fst])
    rwa [hΦ1_fst] at h
  have hΦ1_snd : (W.Φ 1 (x, W.log x y₀)).2 = δ₁ • v₁ := by
    rw [hlog_eq]
    have h2 := congrArg (fun p : TangentBundle I M ↦ (e p).2) hEq1
    have hmbase : m ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' m
    have hxt := (W.Φ_ode 1 ⟨by norm_num, by norm_num⟩ (x, v_init)
      ⟨W.eucBall_subset hx, hv_init_ball⟩).1
    have hinv : φ.symm (W.Φ 1 (x, v_init)).1 = m := by rw [hΦ1_fst]; exact extChartAt_to_inv m
    have hbase1 : φ.symm (W.Φ 1 (x, v_init)).1 ∈ e.baseSet := by rw [hinv]; exact hmbase
    rw [Trivialization.symmL_apply e hbase1, e.apply_mk_symm hbase1] at h2
    rw [h2]
    have h3 : (e ⟨(u₁ 0).proj, δ₁ • (u₁ 0).snd⟩).2 = δ₁ • (e ⟨m, hm ▸ (u₁ 0).snd⟩).2 := by
      have hmk : ∀ {a b : M} (h : a = b) (v : TangentSpace I a),
          (⟨a, δ₁ • v⟩ : TangentBundle I M) = ⟨b, δ₁ • (h ▸ v)⟩ := by
        rintro a _ rfl v; rfl
      rw [hmk hm (u₁ 0).snd, ← e.continuousLinearMapAt_apply_of_mem ℝ hmbase,
        ← e.continuousLinearMapAt_apply_of_mem ℝ hmbase, map_smul]
    rw [h3, ← e.continuousLinearMapAt_apply_of_mem ℝ hmbase]
  set α₂ : ℝ → E := fun t ↦ φ (u₂ t).proj
  have hα₂_src : ∀ t ∈ Icc 0 δ₀, (u₂ t).proj ∈ (chartAt H m).source := fun t ht ↦
    (W.mem_set_iff.mp (h2_mem t ht)).1
  have hδ₀_le_ε : δ₀ ≤ ε / 2 := min_le_left _ _
  have hα₂_hd : HasDerivWithinAt α₂ v₂ (Icc 0 δ₀) 0 := by
    obtain ⟨hα, _⟩ := (S.isGeodesicVelocityCurveOn_iff_coord (uniqueDiffOn_Icc hδ₀_pos) hα₂_src).mp
      (hu₂.mono (Icc_subset_Icc_right (by linarith)))
    exact hα 0 ⟨le_rfl, hδ₀_pos.le⟩
  have hQ₂_hd : HasDerivWithinAt (fun t ↦ W.quad x (α₂ t))
      (2 * S.metricInCoord m y₀ (δ₁ • v₁) v₂) (Icc 0 δ₀) 0 := by
    have h1 := (W.hasFDerivAt_quad hx hy₀).comp_hasDerivWithinAt 0 hα₂_hd
    exact h1.congr_deriv (by simp [hΦ1_snd])
  have hderiv_neg : 2 * S.metricInCoord m y₀ (δ₁ • v₁) v₂ < 0 := by
    have hmbase : m ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' m
    have hv1_symm : e.symmL ℝ m v₁ = hm ▸ (u₁ 0).snd := by
      dsimp only [v₁]
      rw [Trivialization.symmL_apply e hmbase, e.continuousLinearMapAt_apply_of_mem ℝ hmbase]
      exact e.symm_apply_apply_mk hmbase _
    have hv2_symm : e.symmL ℝ m v₂ = (u₂ 0).snd := by
      dsimp only [v₂]
      rw [Trivialization.symmL_apply e hmbase, e.continuousLinearMapAt_apply_of_mem ℝ hmbase]
      exact e.symm_apply_apply_mk hmbase _
    have hn₁' : S.IsFutureNull m (hm ▸ (u₁ 0).snd) := by
      have aux : ∀ {a b : M} (h : a = b) (v : TangentSpace I a),
          S.IsFutureNull a v → S.IsFutureNull b (h ▸ v) := by
        rintro a _ rfl v hv; exact hv
      exact aux hm (u₁ 0).snd hn₁
    have hn₁_fc : S.IsFutureCausal m (hm ▸ (u₁ 0).snd) := ⟨⟨hn₁'.1.1, hn₁'.1.2.le⟩, hn₁'.2⟩
    have hn₂_fc : S.IsFutureCausal m (u₂ 0).snd := ⟨⟨hn₂.1.1, hn₂.1.2.le⟩, hn₂.2⟩
    have hle0 := S.g_futureCausal_le_zero hn₁_fc hn₂_fc
    have hne0 : S.g m (hm ▸ (u₁ 0).snd) (u₂ 0).snd ≠ 0 := fun h0 ↦
      hnotprop ((S.g_futureCausal_eq_zero_iff hn₁_fc hn₂_fc).mp h0).2
    have hlt0 : S.g m (hm ▸ (u₁ 0).snd) (u₂ 0).snd < 0 := lt_of_le_of_ne hle0 hne0
    have heq : S.metricInCoord m y₀ (δ₁ • v₁) v₂ = δ₁ * S.g m (hm ▸ (u₁ 0).snd) (u₂ 0).snd := by
      rw [map_smul, smul_apply, smul_eq_mul, S.metricInCoord_apply]
      have hy0_inv : (extChartAt I m).symm y₀ = m := extChartAt_to_inv m
      rw [hy0_inv, hv1_symm, hv2_symm]
    rw [heq]
    nlinarith
  -- Also `W.quad x y₀ = 0` AND `G(x)(W.log x y₀, T_x) < 0` (since `v_init` is future null at `x`).
  -- First show `(u₁ (-δ₁)).snd` is future null at `(u₁ (-δ₁)).proj`.
  have hu1_neg_null : S.IsFutureNull (u₁ (-δ₁)).proj (u₁ (-δ₁)).snd := by
    have hδ₁_mem : -δ₁ ∈ Icc (-ε) 0 :=
      ⟨by linarith [hδ₁_le.trans (min_le_left (ε / 2) _)], by linarith⟩
    have h0_mem : (0 : ℝ) ∈ Icc (-ε) 0 := ⟨by linarith, le_rfl⟩
    have hgc : S.g (u₁ (-δ₁)).proj (u₁ (-δ₁)).snd (u₁ (-δ₁)).snd = 0 := by
      have h1 := S.g_const_of_isGeodesicVelocityCurveOn (by linarith : -ε < 0) hu₁ hδ₁_mem
      have h2 := S.g_const_of_isGeodesicVelocityCurveOn (by linarith : -ε < 0) hu₁ h0_mem
      rw [h1, ← h2]; exact hn₁.1.2
    have hne_any : ∀ c ∈ Icc (-ε) 0, (u₁ c).snd ≠ 0 := by
      intro c hc h0
      have hconst := S.isGeodesicVelocityCurveOn_const (u₁ c).proj (Icc (-ε) 0)
      have hEq := S.isGeodesicVelocityCurveOn_unique isPreconnected_Icc
        (uniqueDiffOn_Icc (by linarith : -ε < 0)) hu₁ hconst hc (TotalSpace.ext rfl (heq_of_eq h0))
      have h0eq : u₁ 0 = ⟨(u₁ c).proj, 0⟩ := hEq h0_mem
      set ec := trivializationAt E (TangentSpace I) (u₁ c).proj
      have he0 : (ec (u₁ 0)).2 = 0 := by
        rw [h0eq]; exact (ec.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' _)).map_zero
      have hp0 : (u₁ 0).proj = (u₁ c).proj := by rw [h0eq]
      have hbase0 : (u₁ 0).proj ∈ ec.baseSet := by
        rw [hp0]; exact FiberBundle.mem_baseSet_trivializationAt' _
      have hsnd0 : (u₁ 0).snd = 0 := by
        have h1 := ec.symm_apply_apply_mk hbase0 (u₁ 0).snd
        rw [he0] at h1
        have hzero : ec.symm (u₁ 0).proj 0 = 0 := by
          have := (ec.symmL ℝ (u₁ 0).proj).map_zero
          rwa [Trivialization.symmL_apply ec hbase0] at this
        rw [hzero] at h1; exact h1.symm
      exact hn₁.1.1 hsnd0
    have hfut : S.g (u₁ (-δ₁)).proj (u₁ (-δ₁)).snd (S.timeOrientation (u₁ (-δ₁)).proj) < 0 := by
      -- Continuous on `[-ε, 0]`, `< 0` at `0`, never `0` by `posDef_orthogonal_of_timelike`.
      set f : ℝ → ℝ := fun r ↦ S.g (u₁ r).proj (u₁ r).snd (S.timeOrientation (u₁ r).proj)
      have hf_cont : ContinuousOn f (Icc (-δ₁) 0) := by
        intro r hr
        have hsrc_r : (u₁ r).proj ∈ (chartAt H m).source :=
          (W.mem_set_iff.mp (h1_mem r ⟨by linarith [hr.1], hr.2⟩)).1
        have hbase_r : (u₁ r).proj ∈ e.baseSet := by
          simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc_r
        have hneg_le : -ε ≤ -δ₁ := by linarith [hδ₁_le.trans hδ₀_le_ε]
        have hcont_u : ContinuousWithinAt u₁ (Icc (-δ₁) 0) r :=
          (hu₁_cont r ⟨hneg_le.trans hr.1, hr.2⟩).mono (Icc_subset_Icc_left hneg_le)
        have hcont_p : ContinuousWithinAt (fun s ↦ (u₁ s).proj) (Icc (-δ₁) 0) r :=
          (hcont₁ r ⟨hneg_le.trans hr.1, hr.2⟩).mono (Icc_subset_Icc_left hneg_le)
        have hα_c : ContinuousWithinAt (fun s ↦ φ (u₁ s).proj) (Icc (-δ₁) 0) r :=
          (continuousAt_extChartAt' (I := I)
            (by simpa [extChartAt_source] using hsrc_r)).comp_continuousWithinAt
            (f := fun s ↦ (u₁ s).proj) hcont_p
        have hs_u : u₁ r ∈ e.source := by simpa [e.source_eq] using hbase_r
        have hv_c : ContinuousWithinAt (fun s ↦ (e (u₁ s)).2) (Icc (-δ₁) 0) r :=
          (continuous_snd.continuousAt.comp
            (e.continuousOn.continuousAt (e.open_source.mem_nhds hs_u))).comp_continuousWithinAt
            hcont_u
        have hT_c : ContinuousWithinAt (fun s ↦
          (e ⟨(u₁ s).proj, S.timeOrientation (u₁ s).proj⟩).2) (Icc (-δ₁) 0) r :=
          (((e.contMDiffAt_section_iff hbase_r).mp
            (S.timeOrientation_contMDiff (u₁ r).proj)).continuousAt).comp_continuousWithinAt
            (f := fun s ↦ (u₁ s).proj) hcont_p
        set z₀ : E × E × E :=
          (φ (u₁ r).proj, (e (u₁ r)).2, (e ⟨(u₁ r).proj, S.timeOrientation (u₁ r).proj⟩).2)
        have hz₀_t : z₀.1 ∈ φ.target := φ.map_source (by simpa [φ, extChartAt_source] using hsrc_r)
        have hg_at : ContinuousAt (fun z : E × E × E ↦ S.metricInCoord m z.1 z.2.1 z.2.2) z₀ := by
          have hM0 : ContDiffAt ℝ ∞ (S.metricInCoord m) z₀.1 :=
            (S.contDiffOn_metricInCoord m).contDiffAt ((isOpen_extChartAt_target m).mem_nhds hz₀_t)
          exact (((hM0.comp z₀ contDiffAt_fst).clm_apply
            (contDiffAt_fst.comp z₀ contDiffAt_snd)).clm_apply
            (contDiffAt_snd.comp z₀ contDiffAt_snd)).continuousAt
        have hcomp := hg_at.comp_continuousWithinAt
          (f := fun s ↦
            (φ (u₁ s).proj, (e (u₁ s)).2, (e ⟨(u₁ s).proj, S.timeOrientation (u₁ s).proj⟩).2))
          (hα_c.prodMk (hv_c.prodMk hT_c))
        have hEq : EqOn f (fun s ↦ S.metricInCoord m (φ (u₁ s).proj) (e (u₁ s)).2
            (e ⟨(u₁ s).proj, S.timeOrientation (u₁ s).proj⟩).2) (Icc (-δ₁) 0) := by
          intro s hs
          have hsrc_s := (W.mem_set_iff.mp (h1_mem s ⟨by linarith [hs.1], hs.2⟩)).1
          have hbase_s : (u₁ s).proj ∈ e.baseSet := by
            simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc_s
          have hinv_s : φ.symm (φ (u₁ s).proj) = (u₁ s).proj :=
            φ.left_inv (by simpa [φ, extChartAt_source] using hsrc_s)
          dsimp only [f]
          rw [S.metricInCoord_apply, hinv_s, Trivialization.symmL_apply e hbase_s,
            Trivialization.symmL_apply e hbase_s, e.symm_apply_apply_mk hbase_s (u₁ s).snd,
            e.symm_apply_apply_mk hbase_s (S.timeOrientation (u₁ s).proj)]
        exact hcomp.congr (fun s hs ↦ hEq hs) (hEq hr)
      by_contra hnot
      push Not at hnot
      have h0mem : (0 : ℝ) ∈ Icc (f 0) (f (-δ₁)) := ⟨hn₁.2.le, hnot⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (by linarith : -δ₁ ≤ 0) hf_cont h0mem
      have hc_mem : c ∈ Icc (-ε) 0 :=
        ⟨by linarith [hc.1, hδ₁_le.trans (min_le_left (ε / 2) _)], hc.2⟩
      have hgc' : S.g (u₁ c).proj (u₁ c).snd (u₁ c).snd = 0 := by
        have h1 := S.g_const_of_isGeodesicVelocityCurveOn (by linarith : -ε < 0) hu₁ hc_mem
        have h2 := S.g_const_of_isGeodesicVelocityCurveOn (by linarith : -ε < 0) hu₁ h0_mem
        rw [h1, ← h2]; exact hn₁.1.2
      have hpos := S.posDef_orthogonal_of_timelike (S.timeOrientation_timelike (u₁ c).proj)
        (by rw [S.symm]; exact hfc) (hne_any c hc_mem)
      linarith
    exact ⟨⟨hne_any (-δ₁) hδ₁_mem, hgc⟩, hfut⟩
  have hx_src : (u₁ (-δ₁)).proj ∈ (chartAt H m).source :=
    (W.mem_set_iff.mp (h1_mem (-δ₁) ⟨by linarith, by linarith⟩)).1
  have hx_base : (u₁ (-δ₁)).proj ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet] using hx_src
  have hx_inv : φ.symm x = (u₁ (-δ₁)).proj :=
    φ.left_inv (by simpa [φ, extChartAt_source] using hx_src)
  have hv_init_symm : e.symmL ℝ (φ.symm x) v_init = δ₁ • (u₁ (-δ₁)).snd := by
    rw [hx_inv]; dsimp only [v_init]
    rw [map_smul, Trivialization.symmL_apply e hx_base,
      e.continuousLinearMapAt_apply_of_mem ℝ hx_base,
      e.symm_apply_apply_mk hx_base]
  have hQ0 : W.quad x y₀ = 0 := by
    rw [quad, hlog_eq, S.metricInCoord_apply, hv_init_symm, hx_inv]
    simp [map_smul, smul_apply, hu1_neg_null.1.2]
  have hT0_lt : S.metricInCoord m x (W.log x y₀)
      (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) < 0 := by
    rw [hlog_eq, S.metricInCoord_apply, hv_init_symm, hx_inv]
    have hT_eq : e.symmL ℝ (u₁ (-δ₁)).proj
        (e.continuousLinearMapAt ℝ (u₁ (-δ₁)).proj (S.timeOrientation (u₁ (-δ₁)).proj)) =
        S.timeOrientation (u₁ (-δ₁)).proj := by
      rw [Trivialization.symmL_apply e hx_base, e.continuousLinearMapAt_apply_of_mem ℝ hx_base]
      exact e.symm_apply_apply_mk hx_base _
    rw [hT_eq, map_smul, smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hδ₁_pos hu1_neg_null.2
  -- By `hQ₂_hd` with `deriv < 0`, for small `t ∈ (0, δ₁]`, `W.quad x (α₂ t) < 0` AND
  -- `G(x)(W.log x (α₂ t), T_x) < 0`, so `W.log x (α₂ t)` is future timelike.
  have hQ_ev : {t : ℝ | W.quad x (α₂ t) < 0} ∈ 𝓝[Ioo 0 δ₀] 0 := by
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hQ₂_hd).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioo 0 δ₀) ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩)
    filter_upwards [htend.eventually (gt_mem_nhds hderiv_neg), self_mem_nhdsWithin] with t ht htIoo
    have hα₂0 : α₂ 0 = y₀ := rfl
    rw [slope_def_field, hα₂0, hQ0, sub_zero, sub_zero, div_lt_iff₀ htIoo.1, zero_mul] at ht
    exact ht
  have hT_ev : {t : ℝ | S.metricInCoord m x (W.log x (α₂ t))
      (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) < 0} ∈ 𝓝[Ioo 0 δ₀] 0 :=
        by
    have hα₂_cont : ContinuousWithinAt α₂ (Icc 0 δ₀) 0 := hα₂_hd.continuousWithinAt
    have hlog_cont : ContinuousAt (W.log x) y₀ :=
      ((W.log_contDiff.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun z hz ↦ ⟨hx, hz⟩)).contDiffAt (W.isOpen_coordSet.mem_nhds hy₀)).continuousAt
    have hT_cont : Continuous (fun v : E ↦ S.metricInCoord m x v
        (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x)))) :=
      (S.metricInCoord m x).continuous.clm_apply continuous_const
    have hc : ContinuousWithinAt (fun t ↦ S.metricInCoord m x (W.log x (α₂ t))
        (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x)))) (Icc 0 δ₀) 0 :=
      (hT_cont.continuousAt.comp hlog_cont).comp_continuousWithinAt (f := α₂) hα₂_cont
    exact (hc.eventually (gt_mem_nhds hT0_lt)).filter_mono (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  rw [Metric.mem_nhdsWithin_iff] at hQ_ev hT_ev
  obtain ⟨r₄, hr₄, hr₄sub⟩ := hQ_ev
  obtain ⟨r₅, hr₅, hr₅sub⟩ := hT_ev
  set δ₂ : ℝ := min (δ₁ / 2) (min (r₄ / 2) (r₅ / 2))
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hδ₁_pos) (lt_min (half_pos hr₄) (half_pos hr₅))
  have hδ₂_le_d1 : δ₂ ≤ δ₁ / 2 := min_le_left _ _
  have hδ₂_Ioo : δ₂ ∈ Ioo 0 δ₀ := ⟨hδ₂_pos, by linarith⟩
  have hQ_neg : W.quad x (α₂ δ₂) < 0 := hr₄sub ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ₂_pos.le]
    have h : δ₂ ≤ r₄ / 2 := (min_le_right (δ₁ / 2) _).trans (min_le_left (r₄ / 2) _)
    linarith, hδ₂_Ioo⟩
  have hT_neg : S.metricInCoord m x (W.log x (α₂ δ₂))
      (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) < 0 := hr₅sub ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ₂_pos.le]
    have h : δ₂ ≤ r₅ / 2 := (min_le_right (δ₁ / 2) _).trans (min_le_right (r₄ / 2) _)
    linarith, hδ₂_Ioo⟩
  have hprec : S.ChronologicallyPrecedes (u₁ (-δ₁)).proj (u₂ δ₂).proj := by
    have h1 := W.chronologicallyPrecedes_of_log_futureTimelike hx
      (W.mem_set_iff.mp (h2_mem δ₂ ⟨hδ₂_pos.le, hδ₂_Ioo.2.le⟩)).2 ⟨hQ_neg, hT_neg⟩
    have hinv2 : φ.symm (α₂ δ₂) = (u₂ δ₂).proj :=
      φ.left_inv (by simpa [φ, extChartAt_source] using hα₂_src δ₂ ⟨hδ₂_pos.le, hδ₂_Ioo.2.le⟩)
    rwa [hx_inv, hinv2] at h1
  exact ⟨δ₁, δ₂, hδ₁_pos, hδ₁_le.trans ((min_le_left (ε / 2) _).trans (by linarith)),
    hδ₂_pos, (min_le_left (δ₁ / 2) _).trans (by linarith [hδ₁_le.trans (min_le_left (ε / 2) _)]),
    hprec⟩

/-! ### Existence of Whitehead normal convex neighborhoods -/

/-- **Existence of a Whitehead normal convex neighborhood around every point `q : M`.** -/
theorem exists_whiteheadNbhd [T2Space M] [I.Boundaryless] (S : Spacetime I M) (q : M) :
    Nonempty (S.WhiteheadNbhd q) := by
  have : CompleteSpace (E × E) := FiniteDimensional.completeSpace ℝ (E × E)
  set φ := extChartAt I q
  set x₀ := φ q
  obtain ⟨r₀, δ₀, Φ, hr₀, hδ₀, hr₀_sub, hΦ_sm, hΦ0, hΦode⟩ := S.exists_chartGeodesicFlow_zero q
  obtain ⟨r_t, c_t, ℓ, hr_t, hc_t, _, htime_lb⟩ := S.exists_linear_time_lower_bound q
  obtain ⟨c₁, c₂, hc₁, hc₂, heuc_bds⟩ := exists_eucNormSq_bounds (E := E)
  -- Step 1: Scaling identity for `Φ` on `ball x₀ r₀ ×ˢ ball 0 δ₀` for `s, t ∈ [0, 1]`.
  have hΦ_scale : ∀ x ∈ ball x₀ r₀, ∀ v ∈ ball (0 : E) δ₀,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (Φ t (x, s • v)).1 = (Φ (s * t) (x, v)).1 ∧
        (Φ t (x, s • v)).2 = s • (Φ (s * t) (x, v)).2 := by
    intro x hx v hv s hs
    -- Both `z₁ t := Φ t (x, s • v)` and `z₂ t := ((Φ (s * t) (x, v)).1, s • (Φ (s * t) (x, v)).2)`
    -- solve `z' = F (z)` on `[0, 1]` with `z₁ 0 = z₂ 0 = (x, s • v)`.
    have hsv : s • v ∈ ball (0 : E) δ₀ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
      have hvlt : ‖v‖ < δ₀ := mem_ball_zero_iff.mp hv
      nlinarith [hs.2, norm_nonneg v]
    let F : E × E → E × E := fun p ↦ (p.2, -S.christoffel q p.1 p.2 p.2)
    let z₁ : ℝ → E × E := fun t ↦ Φ t (x, s • v)
    let z₂ : ℝ → E × E := fun t ↦ ((Φ (s * t) (x, v)).1, s • (Φ (s * t) (x, v)).2)
    have hz1_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z₁ (F (z₁ t)) t := fun t ht ↦
      (hΦode t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (x, s • v) ⟨hx, hsv⟩).2
    have hz2_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z₂ (F (z₂ t)) t := by
      intro t ht
      have hst0 : 0 ≤ s * t := mul_nonneg hs.1 ht.1
      have hst1 : s * t ≤ 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
      have hst : s * t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
      have hode := (hΦode (s * t) hst (x, v) ⟨hx, hv⟩).2
      have hmul : HasDerivAt (fun r : ℝ ↦ s * r) s t := by
        simpa using (hasDerivAt_id t).const_mul s
      have h1 : HasDerivAt (fun r ↦ (Φ (s * r) (x, v)).1) (s • (Φ (s * t) (x, v)).2) t :=
        ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt (s * t) hode).scomp t hmul
      have h2 : HasDerivAt (fun r ↦ s • (Φ (s * r) (x, v)).2)
          (-S.christoffel q (Φ (s * t) (x, v)).1 (s • (Φ (s * t) (x, v)).2)
            (s • (Φ (s * t) (x, v)).2)) t := by
        have h := (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt (s * t)
          hode).scomp t hmul).const_smul s
        exact h.congr_deriv (by simp [map_smul, smul_apply, smul_neg])
      exact h1.prodMk h2
    have hK_sub : z₁ '' Icc (0 : ℝ) 1 ∪ z₂ '' Icc (0 : ℝ) 1 ⊆ φ.target ×ˢ (univ : Set E) := by
      rintro p (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨(hΦode t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (x, s • v) ⟨hx, hsv⟩).1,
          mem_univ _⟩
      · have hst0 : 0 ≤ s * t := mul_nonneg hs.1 ht.1
        have hst1 : s * t ≤ 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
        exact ⟨(hΦode (s * t) ⟨by linarith, by linarith⟩ (x, v) ⟨hx, hv⟩).1, mem_univ _⟩
    let e := trivializationAt E (TangentSpace I) q
    let u₁ : ℝ → TangentBundle I M :=
      fun t ↦ ⟨φ.symm (z₁ t).1, e.symmL ℝ (φ.symm (z₁ t).1) (z₁ t).2⟩
    let u₂ : ℝ → TangentBundle I M :=
      fun t ↦ ⟨φ.symm (z₂ t).1, e.symmL ℝ (φ.symm (z₂ t).1) (z₂ t).2⟩
    have hmk_geo : ∀ {z : ℝ → E × E},
        (∀ t ∈ Icc (0 : ℝ) 1, (z t).1 ∈ φ.target) →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (F (z t)) t) →
        S.IsGeodesicVelocityCurveOn
          (fun t ↦ (⟨φ.symm (z t).1, e.symmL ℝ (φ.symm (z t).1) (z t).2⟩ : TangentBundle I M))
          (Icc 0 1) := by
      intro z hzt hzd
      have hsrc : ∀ t ∈ Icc (0 : ℝ) 1, φ.symm (z t).1 ∈ (chartAt H q).source := fun t ht ↦ by
        simpa [φ, extChartAt_source] using φ.map_target (hzt t ht)
      rw [S.isGeodesicVelocityCurveOn_iff_coord (uniqueDiffOn_Icc zero_lt_one) hsrc]
      have hα_eq : ∀ t ∈ Icc (0 : ℝ) 1, φ (φ.symm (z t).1) = (z t).1 :=
        fun t ht ↦ φ.right_inv (hzt t ht)
      have hv_eq : ∀ t ∈ Icc (0 : ℝ) 1,
          e.continuousLinearMapAt ℝ (φ.symm (z t).1) (e.symmL ℝ (φ.symm (z t).1) (z t).2) =
            (z t).2 := fun t ht ↦ by
        have hbase : φ.symm (z t).1 ∈ e.baseSet := by
          simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc t ht
        dsimp only [e] at hbase ⊢
        rw [Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) q) hbase]
        change (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ (φ.symm (z t).1)
            ((trivializationAt E (TangentSpace I) q).symm (φ.symm (z t).1) (z t).2) = _
        rw [(trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem ℝ hbase,
          (trivializationAt E (TangentSpace I) q).apply_mk_symm hbase]
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · exact (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t
          (hzd t ht)).hasDerivWithinAt.congr
          (fun r hr ↦ hα_eq r hr) (hα_eq t ht)).congr_deriv (hv_eq t ht).symm
      · refine (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t
          (hzd t ht)).hasDerivWithinAt.congr
          (fun r hr ↦ hv_eq r hr) (hv_eq t ht)).congr_deriv ?_
        change -S.christoffel q (z t).1 (z t).2 (z t).2 =
          -S.christoffel q (φ (φ.symm (z t).1))
            (e.continuousLinearMapAt ℝ (φ.symm (z t).1) (e.symmL ℝ (φ.symm (z t).1) (z t).2))
            (e.continuousLinearMapAt ℝ (φ.symm (z t).1) (e.symmL ℝ (φ.symm (z t).1) (z t).2))
        rw [hα_eq t ht, hv_eq t ht]
    have hu1 : S.IsGeodesicVelocityCurveOn u₁ (Icc 0 1) :=
      hmk_geo (fun t ht ↦ (hK_sub (Or.inl ⟨t, ht, rfl⟩)).1) hz1_hd
    have hu2 : S.IsGeodesicVelocityCurveOn u₂ (Icc 0 1) :=
      hmk_geo (fun t ht ↦ (hK_sub (Or.inr ⟨t, ht, rfl⟩)).1) hz2_hd
    have h0eq : z₁ 0 = z₂ 0 := by
      dsimp only [z₁, z₂]
      rw [mul_zero, hΦ0 (x, s • v) ⟨hx, hsv⟩, hΦ0 (x, v) ⟨hx, hv⟩]
    have hu0 : u₁ 0 = u₂ 0 := by dsimp only [u₁, u₂]; rw [h0eq]
    have hEq := S.isGeodesicVelocityCurveOn_unique isPreconnected_Icc (uniqueDiffOn_Icc zero_lt_one)
      hu1 hu2 ⟨le_rfl, zero_le_one⟩ hu0
    intro t ht
    have h1 := hEq ht
    have hfst : (z₁ t).1 = (z₂ t).1 := by
      have hp := congrArg (fun p : TangentBundle I M ↦ φ p.proj) h1
      simpa [u₁, u₂, φ.right_inv (hK_sub (Or.inl ⟨t, ht, rfl⟩)).1,
        φ.right_inv (hK_sub (Or.inr ⟨t, ht, rfl⟩)).1] using hp
    have hsnd : (z₁ t).2 = (z₂ t).2 := by
      have h2 := congrArg (fun p : TangentBundle I M ↦ (e p).2) h1
      have hb1 : φ.symm (z₁ t).1 ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using
          φ.map_target (hK_sub (Or.inl ⟨t, ht, rfl⟩)).1
      have hb2 : φ.symm (z₂ t).1 ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using
          φ.map_target (hK_sub (Or.inr ⟨t, ht, rfl⟩)).1
      simpa [u₁, u₂, Trivialization.symmL_apply e hb1, Trivialization.symmL_apply e hb2,
        e.apply_mk_symm hb1, e.apply_mk_symm hb2] using h2
    exact ⟨hfst, hsnd⟩
  -- Step 2: Inverse Function Theorem on `Emap (x, v) := (x, (Φ 1 (x, v)).1)` at `(x₀, 0)`.
  let Emap : E × E → E × E := fun p ↦ (p.1, (Φ 1 p).1)
  have hEmap_sm : ContDiffAt ℝ ∞ Emap (x₀, 0) := by
    have h1 : ContDiffOn ℝ ∞ Emap (ball x₀ r₀ ×ˢ ball (0 : E) δ₀) :=
      contDiffOn_fst.prodMk (contDiff_fst.comp_contDiffOn
        (hΦ_sm.comp (contDiffOn_const.prodMk contDiffOn_id)
          (fun p hp ↦ ⟨⟨by norm_num, by norm_num⟩, hp⟩)))
    exact h1.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr₀,
      mem_ball_self hδ₀⟩)
  let L : (E × E) ≃L[ℝ] (E × E) :=
    { toFun := fun p ↦ (p.1, p.1 + p.2)
      invFun := fun p ↦ (p.1, p.2 - p.1)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦ by simp
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by ext <;> simp [add_add_add_comm]
      map_smul' := fun r ⟨a, b⟩ ↦ by ext <;> simp [smul_add]
      continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst) }
  have hEmap_fd : HasFDerivAt Emap (L : (E × E) →L[ℝ] (E × E)) (x₀, 0) := by
    refine (hEmap_sm.differentiableAt (by simp)).hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, w⟩
    apply Prod.ext
    · -- First coordinate is `Prod.fst`!
      have hf : HasFDerivAt (fun p : E × E ↦ (Emap p).1) (ContinuousLinearMap.fst ℝ E E) (x₀, 0) :=
        hasFDerivAt_fst
      have h1 := ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp (x₀, 0)
        (hEmap_sm.differentiableAt (by simp)).hasFDerivAt).unique hf
      exact congrArg (fun f : E × E →L[ℝ] E ↦ f (u, w)) h1
    · -- Second coordinate: evaluate on `(u, 0)` (where `Emap (x, 0) = (x, x)`) and `(0, w)`
      -- via `hΦ_scale`.
      have hdecomp : (u, w) = (u, (0 : E)) + ((0 : E), w) := by ext <;> simp
      rw [hdecomp, map_add]
      have h1 : (fderiv ℝ Emap (x₀, 0) (u, 0)).2 = u := by
        have hEq : id =ᶠ[𝓝 x₀] fun x : E ↦ (Emap (x, (0 : E))).2 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr₀)) fun x hx ↦ by
            have hs := (hΦ_scale x hx 0 (mem_ball_self hδ₀) 0 ⟨le_rfl, zero_le_one⟩ 1
              ⟨zero_le_one, le_rfl⟩).1
            have h2 : (Emap (x, 0)).2 = x := by
              simpa [Emap, hΦ0 (x, 0) ⟨hx, mem_ball_self hδ₀⟩] using hs
            exact h2.symm
        have hcomp1 := (hEmap_sm.differentiableAt (by simp)).hasFDerivAt.comp x₀
          ((hasFDerivAt_id (𝕜 := ℝ) x₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : E) x₀))
        have hcomp2 := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp x₀ hcomp1
        have huniq := (hcomp2.congr_of_eventuallyEq hEq).unique (hasFDerivAt_id x₀)
        simpa using congrArg (fun f : E →L[ℝ] E ↦ f u) huniq
      have h2 : (fderiv ℝ Emap (x₀, 0) (0, w)).2 = w := by
        obtain ⟨c, hcpos, hcw⟩ : ∃ c : ℝ, 0 < c ∧ c • w ∈ ball (0 : E) δ₀ := by
          have hden : 0 < 2 * (‖w‖ + 1) := mul_pos two_pos (by linarith [norm_nonneg w])
          refine ⟨δ₀ / (2 * (‖w‖ + 1)), div_pos hδ₀ hden, ?_⟩
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos hδ₀ hden).le]
          have hlt : ‖w‖ < ‖w‖ + 1 := lt_add_one ‖w‖
          calc δ₀ / (2 * (‖w‖ + 1)) * ‖w‖
              ≤ δ₀ / (2 * (‖w‖ + 1)) * (‖w‖ + 1) :=
                mul_le_mul_of_nonneg_left hlt.le (div_nonneg hδ₀.le hden.le)
            _ = δ₀ / 2 := by field_simp [hden.ne']
            _ < δ₀ := half_lt_self hδ₀
        have hd1 : HasDerivAt (fun s : ℝ ↦ (Emap (x₀, s • (c • w))).2)
            (fderiv ℝ Emap (x₀, 0) (0, c • w)).2 (0 : ℝ) := by
          have hs : HasDerivAt (fun s : ℝ ↦ (x₀, s • (c • w))) ((0 : E), c • w) (0 : ℝ) :=
            (hasDerivAt_const (0 : ℝ) x₀).prodMk
              (((hasDerivAt_id (0 : ℝ)).smul_const (c • w)).congr_deriv (one_smul ℝ (c • w)))
          have h0 : (x₀, (0 : ℝ) • (c • w)) = (x₀, (0 : E)) := by simp
          have hcomp1 : HasDerivAt (fun s : ℝ ↦ Emap (x₀, s • (c • w)))
              (fderiv ℝ Emap (x₀, 0) (0, c • w)) (0 : ℝ) := by
            have h :=
              (h0.symm ▸
              (hEmap_sm.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hs
            rwa [h0] at h
          exact (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp1
        have hd2 : HasDerivWithinAt (fun s : ℝ ↦ (Emap (x₀, s • (c • w))).2) (c • w) (Icc 0 1) 0 :=
          by
          have hode := hΦode 0 ⟨by norm_num, by norm_num⟩ (x₀, c • w) ⟨mem_ball_self hr₀, hcw⟩
          have hd0 : HasDerivWithinAt (fun s : ℝ ↦ (Φ s (x₀, c • w)).1) (c • w) (Icc 0 1) 0 := by
            have h :=
              ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              hode.2).hasDerivWithinAt
              (s := Icc 0 1)
            have h0v : (Φ 0 (x₀, c • w)).2 = c • w :=
              congrArg Prod.snd (hΦ0 (x₀, c • w) ⟨mem_ball_self hr₀, hcw⟩)
            exact h.congr_deriv (by exact h0v)
          exact hd0.congr (fun s hs ↦ by
              simpa [Emap] using (hΦ_scale x₀ (mem_ball_self hr₀) (c • w) hcw s hs 1 ⟨zero_le_one,
                le_rfl⟩).1)
            (by simpa [Emap] using (hΦ_scale x₀ (mem_ball_self hr₀) (c • w) hcw 0 ⟨le_rfl,
              zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1)
        have heqc : (fderiv ℝ Emap (x₀, 0) (0, c • w)).2 = c • w :=
          (hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl,
            zero_le_one⟩)).symm.trans
            (hd2.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩))
        have hsm : ((0 : E), c • w) = c • ((0 : E), w) := by ext <;> simp
        rw [hsm, map_smul] at heqc
        change c • (fderiv ℝ Emap (x₀, 0) (0, w)).2 = c • w at heqc
        exact smul_right_injective E hcpos.ne' heqc
      change (fderiv ℝ Emap (x₀, 0) (u, 0)).2 + (fderiv ℝ Emap (x₀, 0) (0, w)).2 =
        (L (u, 0)).2 + (L (0, w)).2
      rw [h1, h2]
      simp [L]
  -- Apply `ContDiffAt.toOpenPartialHomeomorph`.
  set eInv := hEmap_sm.toOpenPartialHomeomorph Emap hEmap_fd (by simp)
  have h0_src : (x₀, (0 : E)) ∈ eInv.source :=
    hEmap_sm.mem_toOpenPartialHomeomorph_source hEmap_fd (by simp)
  have hEmap0 : Emap (x₀, 0) = (x₀, x₀) := by
    have hs := (hΦ_scale x₀ (mem_ball_self hr₀) 0 (mem_ball_self hδ₀) 0 ⟨le_rfl, zero_le_one⟩ 1
      ⟨zero_le_one, le_rfl⟩).1
    have h2 : (Emap (x₀, 0)).2 = x₀ := by
      simpa [Emap, hΦ0 (x₀, 0) ⟨mem_ball_self hr₀, mem_ball_self hδ₀⟩] using hs
    exact Prod.ext rfl h2
  have h0_tgt : (x₀, x₀) ∈ eInv.target := by
    rw [← hEmap0]; exact hEmap_sm.image_mem_toOpenPartialHomeomorph_target hEmap_fd (by simp)
  have hsymm_sm : ContDiffAt ℝ ∞ eInv.symm (x₀, x₀) := by
    have h := hEmap_sm.to_localInverse hEmap_fd (by simp)
    rw [hEmap0] at h
    exact h
  -- Near `(x₀, 0)`, `fderiv ℝ Emap z` stays close to the equivalence `L`, hence is invertible, so
  -- `eInv.symm` is `C^∞` at every point in an open neighborhood of `(x₀, x₀)`.
  have hEmap_on : ContDiffOn ℝ ∞ Emap (ball x₀ r₀ ×ˢ ball (0 : E) δ₀) :=
    contDiffOn_fst.prodMk (contDiff_fst.comp_contDiffOn
      (hΦ_sm.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun p hp ↦ ⟨⟨by norm_num, by norm_num⟩, hp⟩)))
  have hinv_near : ∀ᶠ z in 𝓝 (x₀, (0 : E)),
      z ∈ ball x₀ r₀ ×ˢ ball (0 : E) δ₀ ∧
      ∃ Le : (E × E) ≃L[ℝ] (E × E), (Le : (E × E) →L[ℝ] (E × E)) = fderiv ℝ Emap z := by
    set cL : ℝ := 1 / (‖(L.symm : (E × E) →L[ℝ] (E × E))‖ + 1)
    have hcL : 0 < cL :=
      one_div_pos.mpr (by linarith [norm_nonneg (L.symm : (E × E) →L[ℝ] (E × E))])
    have hDF_cont : ContinuousAt (fderiv ℝ Emap) (x₀, 0) :=
      ((hEmap_on.of_le (by simp)).continuousOn_fderiv_of_isOpen (isOpen_ball.prod isOpen_ball)
        le_rfl).continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr₀,
          mem_ball_self hδ₀⟩)
    have hDF0 : fderiv ℝ Emap (x₀, 0) = (L : (E × E) →L[ℝ] (E × E)) := hEmap_fd.fderiv
    have hclose : ∀ᶠ z in 𝓝 (x₀, (0 : E)),
      ‖fderiv ℝ Emap z - (L : (E × E) →L[ℝ] (E × E))‖ < cL / 2 :=
      hDF_cont.eventually (by
        rw [hDF0]
        exact Filter.mem_of_superset (Metric.ball_mem_nhds _ (half_pos hcL)) fun _ h ↦ by
          simpa [mem_ball, dist_eq_norm] using h)
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr₀, mem_ball_self hδ₀⟩,
      hclose] with z hz hnorm
    refine ⟨hz, ?_⟩
    have hinj : Function.Injective (fderiv ℝ Emap z).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hvne
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hvne
      have h1 : ‖v‖ ≤ ‖(L.symm : (E × E) →L[ℝ] (E × E))‖ * ‖L v‖ := by
        simpa using le_opNorm (L.symm : (E × E) →L[ℝ] (E × E)) (L v)
      have hLv : cL * ‖v‖ ≤ ‖L v‖ := by
        have hden : 0 < ‖(L.symm : (E × E) →L[ℝ] (E × E))‖ + 1 := by
          linarith [norm_nonneg (L.symm : (E × E) →L[ℝ] (E × E))]
        have h2 : ‖v‖ ≤ (‖(L.symm : (E × E) →L[ℝ] (E × E))‖ + 1) * ‖L v‖ := by
          nlinarith [norm_nonneg (L v)]
        rw [show cL * ‖v‖ = ‖v‖ / (‖(L.symm : (E × E) →L[ℝ] (E × E))‖ + 1) by dsimp [cL]; ring,
          div_le_iff₀ hden]
        linarith
      have hsub : ‖(fderiv ℝ Emap z - (L : (E × E) →L[ℝ] (E × E))) v‖ ≤ (cL / 2) * ‖v‖ :=
        (le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hnorm.le hnv.le)
      have hv0 : fderiv ℝ Emap z v = 0 := hv
      have hsub' : ‖L v‖ ≤ (cL / 2) * ‖v‖ := by
        simpa [sub_apply, hv0] using hsub
      have hhalf : (cL / 2) * ‖v‖ < cL * ‖v‖ := by nlinarith
      linarith
    let leq : (E × E) ≃ₗ[ℝ] (E × E) :=
      LinearEquiv.ofInjectiveEndo (fderiv ℝ Emap z).toLinearMap hinj
    exact ⟨leq.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  have hsymm_ev : ∀ᶠ p in 𝓝 (x₀, x₀), p ∈ eInv.target ∧ ContDiffAt ℝ ∞ eInv.symm p ∧
      eInv.symm p ∈ ball x₀ r₀ ×ˢ ball (0 : E) δ₀ := by
    have h1 := eInv.open_target.mem_nhds h0_tgt
    have hsymm0 : eInv.symm (x₀, x₀) = (x₀, 0) := by
      rw [← hEmap0]; exact eInv.left_inv h0_src
    have h2 : ∀ᶠ p in 𝓝 (x₀, x₀), eInv.symm p ∈ ball x₀ r₀ ×ˢ ball (0 : E) δ₀ ∧
        ∃ Le : (E × E) ≃L[ℝ] (E × E), (Le : (E × E) →L[ℝ] (E × E)) = fderiv ℝ Emap (eInv.symm p) :=
      hsymm_sm.continuousAt.eventually (by rw [hsymm0]; exact hinv_near)
    filter_upwards [h1, h2] with p hp1 ⟨hp_ball, Le, hLe⟩
    have hsm_p : ContDiffAt ℝ ∞ Emap (eInv.symm p) :=
      hEmap_on.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hp_ball)
    have hfd_p : HasFDerivAt Emap (Le : (E × E) →L[ℝ] (E × E)) (eInv.symm p) := by
      rw [hLe]; exact (hsm_p.differentiableAt (by simp)).hasFDerivAt
    exact ⟨hp1, eInv.contDiffAt_symm hp1 hfd_p hsm_p, hp_ball⟩
  -- Step 3: Strict convexity radius `r_conv > 0` for `eucNormSq (α t - x₀)`.
  -- Bound `|eucInner u (S.christoffel q z v v)|` via basis entries (avoiding nested CLM norm
  -- synthesis).
  let bas := Module.finBasis ℝ E
  have hentry_bd (i j k : Fin (Module.finrank ℝ E)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedBall x₀ (r₀ / 2),
        |eucInner (bas k) (S.christoffel q z (bas i) (bas j))| ≤ M := by
    have hsm_ij : ContinuousOn (fun z ↦
      S.christoffel q z (bas i) (bas j)) (closedBall x₀ (r₀ / 2)) :=
      (((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := bas i))).clm_apply
        (contDiffOn_const (c := bas j))).continuousOn.mono
        ((closedBall_subset_ball (half_lt_self hr₀)).trans hr₀_sub)
    have hcont_ijk : ContinuousOn (fun z ↦ eucInner (bas k) (S.christoffel q z (bas i) (bas j)))
        (closedBall x₀ (r₀ / 2)) := by
      have hlin : Continuous (fun w : E ↦ eucInner (bas k) w) := by
        have hEq : (fun w : E ↦ eucInner (bas k) w) = fun w ↦ bas.repr w k := by
          funext w
          simp [eucInner, bas, Finsupp.single_apply]
        rw [hEq]
        exact (LinearMap.toContinuousLinearMap (bas.coord k)).continuous
      exact hlin.comp_continuousOn hsm_ij
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (r₀ / 2)).exists_bound_of_continuousOn hcont_ijk
    exact ⟨max M 0, le_max_right _ _, fun z hz ↦
      (Real.norm_eq_abs _ ▸ hM z hz).trans (le_max_left _ _)⟩
  set M_tot : ℝ := ∑ i, ∑ j, ∑ k, (hentry_bd i j k).choose
  have hM_tot_nonneg : 0 ≤ M_tot :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      (hentry_bd i j k).choose_spec.1
  set CΓ : ℝ := M_tot + 1
  have hCΓ_pos : 0 < CΓ := by linarith
  set r_conv : ℝ := min (r₀ / 2) (1 / (2 * Real.sqrt c₂ * CΓ))
  have hr_conv_pos : 0 < r_conv := lt_min (half_pos hr₀) (by positivity)
  have hconvex_on : ∀ x ∈ ball x₀ r₀, ∀ v ∈ ball (0 : E) δ₀,
      (∀ t ∈ Icc (0 : ℝ) 1, (Φ t (x, v)).1 ∈ ball x₀ r_conv) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        eucNormSq ((Φ t (x, v)).1 - x₀) ≤
          max (eucNormSq (x - x₀)) (eucNormSq ((Φ 1 (x, v)).1 - x₀)) := by
    intro x hx v hv hin t ht
    let α : ℝ → E := fun r ↦ (Φ r (x, v)).1
    let vel : ℝ → E := fun r ↦ (Φ r (x, v)).2
    let f : ℝ → ℝ := fun r ↦ eucNormSq (α r - x₀)
    let f' : ℝ → ℝ := fun r ↦ 2 * eucInner (α r - x₀) (vel r)
    have hf_d : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' r) r := by
      intro r hr
      have hαd : HasDerivAt (fun s ↦ α s - x₀) (vel r) r := by
        simpa using ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r
          (hΦode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ (x, v) ⟨hx, hv⟩).2).sub_const x₀
      have h1 := eucInner_hasDerivAt (u' := vel) (v' := vel) hαd hαd
      refine h1.congr_deriv ?_
      dsimp only [f']
      rw [eucInner_symm (vel r) (α r - x₀)]; ring
    have hf'_d : ∀ r ∈ Icc (0 : ℝ) 1,
        HasDerivAt f' (2 * eucNormSq (vel r) -
          2 * eucInner (α r - x₀) (S.christoffel q (α r) (vel r) (vel r))) r := by
      intro r hr
      have hode := (hΦode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ (x, v) ⟨hx, hv⟩).2
      have hαd : HasDerivAt (fun s ↦ α s - x₀) (vel r) r := by
        simpa using ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r hode).sub_const
          x₀
      have hvd : HasDerivAt vel (-S.christoffel q (α r) (vel r) (vel r)) r :=
        (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt r hode
      have h1 := (eucInner_hasDerivAt (u' := vel)
        (v' := fun s ↦ -S.christoffel q (α s) (vel s) (vel s)) hαd hvd).const_mul 2
      refine h1.congr_deriv ?_
      have hneg : eucInner (α r - x₀) (-S.christoffel q (α r) (vel r) (vel r)) =
          -eucInner (α r - x₀) (S.christoffel q (α r) (vel r) (vel r)) := by
        rw [eucInner_symm, show -S.christoffel q (α r) (vel r) (vel r) =
          (-1 : ℝ) • S.christoffel q (α r) (vel r) (vel r) by simp, eucInner_smul_left,
            eucInner_symm]
        ring
      rw [hneg, show eucInner (vel r) (vel r) = eucNormSq (vel r) from rfl]
      ring
    have hf''_nonneg : ∀ r ∈ Icc (0 : ℝ) 1,
        0 ≤ 2 * eucNormSq (vel r) -
          2 * eucInner (α r - x₀) (S.christoffel q (α r) (vel r) (vel r)) := by
      intro r hr
      have hball : α r ∈ ball x₀ r_conv := hin r hr
      have hdist : ‖α r - x₀‖ < r_conv := by simpa [mem_ball, dist_eq_norm] using hball
      have hcb : α r ∈ closedBall x₀ (r₀ / 2) :=
        ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hball)
      -- Bound `|eucInner (α r - x₀) (Γ(α r)(vel r, vel r))|` via basis expansion.
      have hexp : eucInner (α r - x₀) (S.christoffel q (α r) (vel r) (vel r)) =
          ∑ i, ∑ j, ∑ k, (bas.repr (α r - x₀) k * bas.repr (vel r) i * bas.repr (vel r) j) *
            eucInner (bas k) (S.christoffel q (α r) (bas i) (bas j)) := by
        have hcomp (u w : E) : eucInner u w = ∑ k, bas.repr u k * eucInner (bas k) w := by
          simp [eucInner, bas, Finsupp.single_apply]
        rw [hcomp (α r - x₀) (S.christoffel q (α r) (vel r) (vel r))]
        have hlin (k : Fin (Module.finrank ℝ E)) :
            eucInner (bas k) (S.christoffel q (α r) (vel r) (vel r)) =
              ∑ i, ∑ j, (bas.repr (vel r) i * bas.repr (vel r) j) *
                eucInner (bas k) (S.christoffel q (α r) (bas i) (bas j)) := by
          have hEq : ∀ w : E, eucInner (bas k) w = bas.coord k w := fun w ↦ by
            simp [eucInner, bas, Finsupp.single_apply]
          simp_rw [hEq]
          conv_lhs => rw [← bas.sum_repr (vel r)]
          simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hlin, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have hcoord_le (u : E) (m : Fin (Module.finrank ℝ E)) :
          |bas.repr u m| ≤ Real.sqrt (eucNormSq u) := by
        rw [← Real.sqrt_sq_eq_abs]
        apply Real.sqrt_le_sqrt
        have h1 : bas.repr u m ^ 2 = bas.repr u m * bas.repr u m := sq _
        rw [h1]
        exact Finset.single_le_sum (f := fun j ↦ bas.repr u j * bas.repr u j)
          (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ m)
      have habs_le : |eucInner (α r - x₀) (S.christoffel q (α r) (vel r) (vel r))| ≤
          M_tot * Real.sqrt (eucNormSq (α r - x₀)) * eucNormSq (vel r) := by
        rw [hexp]
        have htri : |∑ i, ∑ j, ∑ k,
          (bas.repr (α r - x₀) k * bas.repr (vel r) i * bas.repr (vel r) j) *
            eucInner (bas k) (S.christoffel q (α r) (bas i) (bas j))| ≤
            ∑ i, ∑ j, ∑ k, |(bas.repr (α r - x₀) k * bas.repr (vel r) i * bas.repr (vel r) j) *
              eucInner (bas k) (S.christoffel q (α r) (bas i) (bas j))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
            Finset.abs_sum_le_sum_abs _ _)
        refine htri.trans ?_
        have hterm (i j k) :
            |(bas.repr (α r - x₀) k * bas.repr (vel r) i * bas.repr (vel r) j) *
              eucInner (bas k) (S.christoffel q (α r) (bas i) (bas j))| ≤
            (hentry_bd i j k).choose * Real.sqrt (eucNormSq (α r - x₀)) * eucNormSq (vel r) := by
          rw [abs_mul, abs_mul, abs_mul]
          have hk := hcoord_le (α r - x₀) k
          have hi := hcoord_le (vel r) i
          have hj := hcoord_le (vel r) j
          have hm := (hentry_bd i j k).choose_spec.2 (α r) hcb
          have hsq : Real.sqrt (eucNormSq (vel r)) * Real.sqrt (eucNormSq (vel r)) =
            eucNormSq (vel r) :=
            Real.mul_self_sqrt (eucNormSq_nonneg _)
          have h1 : |bas.repr (α r - x₀) k| * |bas.repr (vel r) i| * |bas.repr (vel r) j| ≤
              Real.sqrt (eucNormSq (α r - x₀)) * eucNormSq (vel r) := by
            calc |bas.repr (α r - x₀) k| * |bas.repr (vel r) i| * |bas.repr (vel r) j|
                ≤ Real.sqrt (eucNormSq (α r - x₀)) * Real.sqrt (eucNormSq (vel r)) *
                    Real.sqrt (eucNormSq (vel r)) := by gcongr
              _ = Real.sqrt (eucNormSq (α r - x₀)) *
                    (Real.sqrt (eucNormSq (vel r)) * Real.sqrt (eucNormSq (vel r))) := by ring
              _ = Real.sqrt (eucNormSq (α r - x₀)) * eucNormSq (vel r) := by rw [hsq]
          calc |bas.repr (α r - x₀) k| * |bas.repr (vel r) i| * |bas.repr (vel r) j| *
                |eucInner (bas k) (S.christoffel q (α r) (bas i) (bas j))|
              ≤ (Real.sqrt (eucNormSq (α r - x₀)) * eucNormSq (vel r)) * (hentry_bd i j k).choose :=
                mul_le_mul h1 hm (abs_nonneg _)
                  (mul_nonneg (Real.sqrt_nonneg _) (eucNormSq_nonneg _))
            _ = (hentry_bd i j k).choose * Real.sqrt (eucNormSq (α r - x₀)) * eucNormSq (vel r) :=
              by ring
        calc ∑ i, ∑ j, ∑ k, |(bas.repr (α r - x₀) k * bas.repr (vel r) i * bas.repr (vel r) j) *
              eucInner (bas k) (S.christoffel q (α r) (bas i) (bas j))|
            ≤ ∑ i, ∑ j, ∑ k, (hentry_bd i j k).choose *
                Real.sqrt (eucNormSq (α r - x₀)) * eucNormSq (vel r) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                Finset.sum_le_sum fun k _ ↦ hterm i j k
          _ = M_tot * Real.sqrt (eucNormSq (α r - x₀)) * eucNormSq (vel r) := by
              simp only [M_tot, Finset.sum_mul]
      have hsq1 : Real.sqrt (eucNormSq (α r - x₀)) ≤ Real.sqrt c₂ * r_conv := by
        calc Real.sqrt (eucNormSq (α r - x₀))
            ≤ Real.sqrt (c₂ * ‖α r - x₀‖ ^ 2) := Real.sqrt_le_sqrt (heuc_bds (α r - x₀)).2
          _ = Real.sqrt c₂ * ‖α r - x₀‖ := by
              rw [Real.sqrt_mul hc₂.le, Real.sqrt_sq (norm_nonneg _)]
          _ ≤ Real.sqrt c₂ * r_conv := by gcongr
      have hprod_le : M_tot * Real.sqrt (eucNormSq (α r - x₀)) ≤ 1 / 2 := by
        have hr_le : r_conv ≤ 1 / (2 * Real.sqrt c₂ * CΓ) := min_le_right _ _
        have hpos_sc : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
        calc M_tot * Real.sqrt (eucNormSq (α r - x₀))
            ≤ CΓ * (Real.sqrt c₂ * r_conv) :=
              mul_le_mul (by dsimp [CΓ]; linarith) hsq1 (Real.sqrt_nonneg _) hCΓ_pos.le
          _ ≤ CΓ * (Real.sqrt c₂ * (1 / (2 * Real.sqrt c₂ * CΓ))) := by gcongr
          _ = 1 / 2 := by field_simp [hCΓ_pos.ne', hpos_sc.ne']
      have hbound : eucInner (α r - x₀) (S.christoffel q (α r) (vel r) (vel r)) ≤
          (1 / 2) * eucNormSq (vel r) :=
        (le_abs_self _).trans
          (habs_le.trans (mul_le_mul_of_nonneg_right hprod_le (eucNormSq_nonneg _)))
      linarith [eucNormSq_nonneg (vel r)]
    -- Since `f'` is monotone on `[0, 1]`, `f t ≤ max (f 0) (f 1)` by MVT.
    have hf'_mono : MonotoneOn f' (Icc (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun r hr ↦ (hf'_d r hr).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hf'_d r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        (fun r hr ↦
          by rw [(hf'_d r (interior_subset hr)).deriv]; exact hf''_nonneg r (interior_subset hr))
    have hf0_eq : f 0 = eucNormSq (x - x₀) := by
      dsimp only [f, α]; rw [hΦ0 (x, v) ⟨hx, hv⟩]
    rw [← hf0_eq]
    change f t ≤ max (f 0) (f 1)
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact le_max_left _ _
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact le_max_right _ _
    by_contra hgt
    push Not at hgt
    have hf_cont : ContinuousOn f (Icc 0 1) :=
      fun r hr ↦ (hf_d r hr).continuousAt.continuousWithinAt
    obtain ⟨c₁', hc₁', hmv₁⟩ := exists_deriv_eq_slope f ht0
      (hf_cont.mono (Icc_subset_Icc_right ht.2))
      (fun r hr ↦ (hf_d r ⟨hr.1.le, hr.2.le.trans ht.2⟩).differentiableAt.differentiableWithinAt)
    obtain ⟨c₂', hc₂', hmv₂⟩ := exists_deriv_eq_slope f ht1
      (hf_cont.mono (Icc_subset_Icc_left ht.1))
      (fun r hr ↦ (hf_d r ⟨ht.1.trans hr.1.le, hr.2.le⟩).differentiableAt.differentiableWithinAt)
    have h1 : f' c₁' = (f t - f 0) / (t - 0) :=
      (hf_d c₁' ⟨hc₁'.1.le, hc₁'.2.le.trans ht.2⟩).deriv.symm.trans hmv₁
    have h2 : f' c₂' = (f 1 - f t) / (1 - t) :=
      (hf_d c₂' ⟨ht.1.trans hc₂'.1.le, hc₂'.2.le⟩).deriv.symm.trans hmv₂
    have hpos1 : 0 < f' c₁' := by
      rw [h1]; exact div_pos (by linarith [le_max_left (f 0) (f 1)]) (by linarith)
    have hneg2 : f' c₂' < 0 := by
      rw [h2]; exact div_neg_of_neg_of_pos (by linarith [le_max_right (f 0) (f 1)]) (by linarith)
    have hle12 : f' c₁' ≤ f' c₂' := hf'_mono
      ⟨hc₁'.1.le, hc₁'.2.le.trans ht.2⟩ ⟨ht.1.trans hc₂'.1.le, hc₂'.2.le⟩
      (hc₁'.2.trans hc₂'.1).le
    linarith
  -- Step 4: Choose `δ_small > 0` and `ρ > 0` so everything stays inside `ball x₀ r_conv` and
  -- `eInv`.
  -- Tube lemma on `[0, 1] × {(x₀, 0)}` for `Φ` landing in `ball x₀ r_conv`:
  have hΦ_x0 : ∀ t ∈ Icc (0 : ℝ) 1, (Φ t (x₀, 0)).1 = x₀ := fun t ht ↦ by
    have h := (hΦ_scale x₀ (mem_ball_self hr₀) 0 (mem_ball_self hδ₀) 0 ⟨le_rfl, zero_le_one⟩ t ht).1
    simpa [hΦ0 (x₀, 0) ⟨mem_ball_self hr₀, mem_ball_self hδ₀⟩] using h
  have hΦ_cont_dom : ContinuousOn (fun p : ℝ × E × E ↦ (Φ p.1 p.2).1)
      (Ioo (-2 : ℝ) 2 ×ˢ (ball x₀ r₀ ×ˢ ball (0 : E) δ₀)) :=
    continuous_fst.comp_continuousOn hΦ_sm.continuousOn
  have hopen_pre : IsOpen ((Ioo (-2 : ℝ) 2 ×ˢ (ball x₀ r₀ ×ˢ ball (0 : E) δ₀)) ∩
      (fun p : ℝ × E × E ↦ (Φ p.1 p.2).1) ⁻¹' ball x₀ r_conv) :=
    hΦ_cont_dom.isOpen_inter_preimage (isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)) isOpen_ball
  obtain ⟨Ut, Uz, _, hUz_open, hIcc_sub, hx0_Uz, hprod_sub⟩ :=
    generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (isCompact_singleton (x := (x₀, (0 : E)))) hopen_pre
      (by
        rintro ⟨t, z⟩ ⟨ht, hz⟩
        have hz' : z = (x₀, (0 : E)) := mem_singleton_iff.mp hz
        subst hz'
        exact ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_ball_self hr₀, mem_ball_self hδ₀⟩,
          by change (Φ t (x₀,
            0)).1 ∈ ball x₀ r_conv; rw [hΦ_x0 t ht]; exact mem_ball_self hr_conv_pos⟩)
  -- Intersect `Uz` with `eInv.source` and `ball x₀ r₀ ×ˢ ball 0 δ₀` to get `ball x₀ r_src ×ˢ ball 0
  -- δ₁`.
  have hsrc_nhds : (Uz ∩ eInv.source ∩ (ball x₀ r₀ ×ˢ ball (0 : E) δ₀)) ∈ 𝓝 (x₀, (0 : E)) :=
    inter_mem
      (inter_mem (hUz_open.mem_nhds (hx0_Uz (mem_singleton _))) (eInv.open_source.mem_nhds h0_src))
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr₀, mem_ball_self hδ₀⟩)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hsrc_nhds
  obtain ⟨Ux, hUx, Uv, hUv, hUxv_sub⟩ := hsrc_nhds
  obtain ⟨r_src, hr_src, hr_src_sub⟩ := Metric.mem_nhds_iff.mp hUx
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hUv
  -- Now shrink around `(x₀, x₀)` so `eInv.symm` maps `ball x₀ r₂ ×ˢ ball x₀ r₂` into `ball x₀ r_src
  -- ×ˢ ball 0 δ₁`.
  have hsymm0 : eInv.symm (x₀, x₀) = (x₀, 0) := by rw [← hEmap0]; exact eInv.left_inv h0_src
  have htgt_nhds : {p : E × E | p ∈ eInv.target ∧ ContDiffAt ℝ ∞ eInv.symm p ∧
      eInv.symm p ∈ ball x₀ r_src ×ˢ ball (0 : E) δ₁} ∈ 𝓝 (x₀, x₀) := by
    have h1 := hsymm_ev
    have h2 := hsymm_sm.continuousAt.eventually (by
      rw [hsymm0];
      exact (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr_src, mem_ball_self hδ₁⟩)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1.1, hp1.2.1, hp2⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at htgt_nhds
  obtain ⟨W₁, hW₁, W₂, hW₂, hW_sub⟩ := htgt_nhds
  obtain ⟨r₁', hr₁', hr₁'sub⟩ := Metric.mem_nhds_iff.mp hW₁
  obtain ⟨r₂', hr₂', hr₂'sub⟩ := Metric.mem_nhds_iff.mp hW₂
  set r_all : ℝ := min r₀ (min r_t (min r_src (min r₁' r₂')))
  have hr_all : 0 < r_all := lt_min hr₀ (lt_min hr_t (lt_min hr_src (lt_min hr₁' hr₂')))
  -- Choose `ρ > 0` so `eucNormSq (x - x₀) < ρ² → ‖x - x₀‖ < r_all` (via `c₁ * ‖u‖² ≤ eucNormSq
  -- u`).
  set ρ : ℝ := Real.sqrt c₁ * r_all
  have hρ : 0 < ρ := mul_pos (Real.sqrt_pos.mpr hc₁) hr_all
  have heuc_sub : ∀ x : E, eucNormSq (x - x₀) < ρ ^ 2 → x ∈ ball x₀ r_all := by
    intro x hx
    rw [mem_ball, dist_eq_norm]
    have h1 : c₁ * ‖x - x₀‖ ^ 2 < c₁ * r_all ^ 2 := by
      have hρsq : ρ ^ 2 = c₁ * r_all ^ 2 := by
        dsimp [ρ]; rw [mul_pow, Real.sq_sqrt hc₁.le]
      linarith [(heuc_bds (x - x₀)).1, hρsq]
    have h2 : ‖x - x₀‖ ^ 2 < r_all ^ 2 := lt_of_mul_lt_mul_left h1 hc₁.le
    nlinarith [norm_nonneg (x - x₀)]
  have hr_all_le_r0 : r_all ≤ r₀ := min_le_left _ _
  have hr_all_le_rt : r_all ≤ r_t := (min_le_right _ _).trans (min_le_left _ _)
  have hr_all_le_rsrc : r_all ≤ r_src :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_all_le_r1 : r_all ≤ r₁' :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_all_le_r2 : r_all ≤ r₂' :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmem_W (x y : E) (hx : eucNormSq (x - x₀) < ρ ^ 2) (hy : eucNormSq (y - x₀) < ρ ^ 2) :
      (x, y) ∈ eInv.target ∧ ContDiffAt ℝ ∞ eInv.symm (x, y) ∧
        eInv.symm (x, y) ∈ ball x₀ r_src ×ˢ ball (0 : E) δ₁ :=
    hW_sub ⟨hr₁'sub (ball_subset_ball hr_all_le_r1 (heuc_sub x hx)),
      hr₂'sub (ball_subset_ball hr_all_le_r2 (heuc_sub y hy))⟩
  have hδ₁_le_δ₀ : ball (0 : E) δ₁ ⊆ ball (0 : E) δ₀ := fun v hv ↦ by
    have hp : (x₀, v) ∈ Uz ∩ eInv.source ∩ (ball x₀ r₀ ×ˢ ball (0 : E) δ₀) :=
      hUxv_sub ⟨hr_src_sub (mem_ball_self hr_src), hδ₁_sub hv⟩
    exact hp.2.2
  refine ⟨⟨r₀, hr₀, δ₁, hδ₁, ρ, hρ, Φ, fun x y ↦ (eInv.symm (x, y)).2, ℓ, c_t, hc_t,
    hr₀_sub, fun x hx ↦ ball_subset_ball hr_all_le_r0 (heuc_sub x hx),
    hΦ_sm.mono (prod_mono Subset.rfl (prod_mono Subset.rfl hδ₁_le_δ₀)),
    fun z hz ↦ hΦ0 z ⟨hz.1, hδ₁_le_δ₀ hz.2⟩,
    fun t ht z hz ↦ hΦode t ht z ⟨hz.1, hδ₁_le_δ₀ hz.2⟩,
    fun x hx v hv ↦ hΦ_scale x hx v (hδ₁_le_δ₀ hv),
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `log_contDiff`
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact (contDiffAt_snd.comp (x, y) (hmem_W x y hx hy).2.1).contDiffWithinAt
  · -- `log_mem_ball`
    intro x y hx hy
    exact (hmem_W x y hx hy).2.2.2
  · -- `exp_log`
    intro x y hx hy
    have hinv := eInv.right_inv (hmem_W x y hx hy).1
    have hfst : (eInv.symm (x, y)).1 = x := by
      have h := congrArg Prod.fst hinv
      simpa [eInv, Emap] using h
    have hsnd : (Φ 1 (eInv.symm (x, y))).1 = y := by
      have h := congrArg Prod.snd hinv
      simpa [eInv, Emap] using h
    have hp_eq : (x, (eInv.symm (x, y)).2) = eInv.symm (x, y) := Prod.ext hfst.symm rfl
    rw [hp_eq]
    exact hsnd
  · -- `log_exp`
    intro x v hx hv hexp
    have hx' : x ∈ ball x₀ r_src := ball_subset_ball hr_all_le_rsrc (heuc_sub x hx)
    have hp : (x, v) ∈ Uz ∩ eInv.source ∩ (ball x₀ r₀ ×ˢ ball (0 : E) δ₀) :=
      hUxv_sub ⟨hr_src_sub hx', hδ₁_sub hv⟩
    have hinv := eInv.left_inv hp.1.2
    exact congrArg Prod.snd hinv
  · -- `convex_geo`
    intro x y hx hy t ht
    have hmem := hmem_W x y hx hy
    have hinv := eInv.right_inv hmem.1
    have hfst : (eInv.symm (x, y)).1 = x := by simpa [eInv, Emap] using congrArg Prod.fst hinv
    have hlog_v : (eInv.symm (x, y)).2 ∈ ball (0 : E) δ₁ := hmem.2.2.2
    have hx_src : x ∈ ball x₀ r_src := ball_subset_ball hr_all_le_rsrc (heuc_sub x hx)
    have hp : (x, (eInv.symm (x, y)).2) ∈ Uz ∩ eInv.source ∩ (ball x₀ r₀ ×ˢ ball (0 : E) δ₀) :=
      hUxv_sub ⟨hr_src_sub hx_src, hδ₁_sub hlog_v⟩
    have hin_conv : ∀ r ∈ Icc (0 : ℝ) 1, (Φ r (x, (eInv.symm (x, y)).2)).1 ∈ ball x₀ r_conv :=
      fun r hr ↦ by
        have h1 : (r, (x, (eInv.symm (x, y)).2)) ∈
            (Ioo (-2 : ℝ) 2 ×ˢ (ball x₀ r₀ ×ˢ ball (0 : E) δ₀)) ∩
              (fun p : ℝ × E × E ↦ (Φ p.1 p.2).1) ⁻¹' ball x₀ r_conv :=
          hprod_sub ⟨hIcc_sub hr, hp.1.1⟩
        exact h1.2
    have hle := hconvex_on x (ball_subset_ball hr_all_le_r0 (heuc_sub x hx)) _ hp.2.2 hin_conv t ht
    have hΦ1 : (Φ 1 (x, (eInv.symm (x, y)).2)).1 = y := by
      have hp_eq : (x, (eInv.symm (x, y)).2) = eInv.symm (x, y) := Prod.ext hfst.symm rfl
      rw [hp_eq]; simpa [eInv, Emap] using congrArg Prod.snd hinv
    rw [hΦ1] at hle
    exact hle.trans_lt (max_lt hx hy)
  · -- `time_lower`
    intro x hx v hvv hvT
    exact htime_lb x (ball_subset_ball hr_all_le_rt (heuc_sub x hx)) v hvv hvT

end WhiteheadNbhd

end Spacetime

end Lorentzian
