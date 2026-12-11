/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Algebra
public import MathlibExt.Geometry.Manifold.Lorentzian.Causal
public import MathlibExt.Geometry.Manifold.IntegralCurve.MaximalFlowDomain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Connected.Clopen
import MathlibExt.Geometry.Manifold.ExhaustionFunction
import MathlibExt.Topology.FrontierProjection

/-!
# Chronological structure, Cauchy splitting, and noncompactness of future frontiers

This file establishes the topological half of Penrose's singularity theorem on any connected,
Hausdorff, second-countable smooth spacetime `S : Lorentzian.Spacetime I M` without boundary.

## Main definitions and results

* `Lorentzian.Spacetime.completeTimelikeField`: given a smooth exhaustion function `f : M → ℝ`,
  the rescaled smooth future-directed timelike vector field
  `V(x) = (1 + (df_x(T_x))²)^{-1/2} T_x`, whose integral curves are complete, `C^∞`, future-directed
  timelike, and inextendible.
* `Lorentzian.Spacetime.IsFutureTimelikeCurveOn`, `Lorentzian.Spacetime.ChronologicallyPrecedes`,
  `Lorentzian.Spacetime.chronologicalFuture`, `Lorentzian.Spacetime.chronologicalPast`:
  piecewise smooth future-directed timelike curves on compact intervals and the chronological
  relations `I⁺` and `I⁻`, proved to be open.
* `Lorentzian.Spacetime.not_chronologicallyPrecedes_self`: a spacetime with a Cauchy hypersurface
  is chronological (contains no closed timelike curves).
* `Lorentzian.Spacetime.cauchyTime` and `Lorentzian.Spacetime.cauchySplittingHomeomorph`:
  the flow of `completeTimelikeField` gives a homeomorphism `C × ℝ ≃ₜ M` with
  `I⁺(C) = {τ > 0}`, `I⁻(C) = {τ < 0}`, and `C = {τ = 0}`.
* `Lorentzian.Spacetime.not_isCompact_frontier_chronologicalFuture`: for every nonempty compact
  subset `K ⊆ M` of a connected spacetime with a noncompact Cauchy hypersurface `C`, the frontier
  `∂ I⁺(K)` is nonempty and noncompact.
-/

@[expose] public section

open Bundle Set Filter Topology Function ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace Lorentzian

namespace Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### Chart derivatives and smoothness/inextendibility of integral curves -/

omit [FiniteDimensional ℝ E] in
/-- The manifold derivative of `extChartAt I q` at any `x ∈ (chartAt H q).source` coincides with
the tangent bundle trivialization's `continuousLinearMapAt ℝ x`. -/
private lemma hasMFDerivAt_extChartAt_eq_triv [I.Boundaryless] {q x : M}
    (hx : x ∈ (chartAt H q).source) :
    HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I q) x
      ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x) := by
  have h1 := hasMFDerivAt_extChartAt (I := I) hx
  refine h1.congr_mfderiv ?_
  ext w
  rw [mfderiv_chartAt_eq_tangentCoordChange hx,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]

omit [FiniteDimensional ℝ E] in
/-- The manifold derivative of `(extChartAt I q).symm` at any `z ∈ (extChartAt I q).target`
coincides with the tangent bundle trivialization's `symmL ℝ ((extChartAt I q).symm z)`. -/
private lemma hasMFDerivAt_extChartAt_symm_eq_symmL [I.Boundaryless] {q : M} {z : E}
    (hz : z ∈ (extChartAt I q).target) :
    HasMFDerivAt 𝓘(ℝ, E) I (extChartAt I q).symm z
      ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm z)) := by
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  set x := φ.symm z
  have hx_src : x ∈ (chartAt H q).source := by
    simpa [φ, x, extChartAt_source] using φ.map_target hz
  have hx_base : x ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet] using hx_src
  have hmd : MDifferentiableAt 𝓘(ℝ, E) I φ.symm z :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := 1) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hz)).mdifferentiableAt one_ne_zero
  refine hmd.hasMFDerivAt.congr_mfderiv ?_
  have hcomp_id := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) hz
  rw [I.range_eq_univ, mfderivWithin_univ] at hcomp_id
  have hφ_eq : mfderiv I 𝓘(ℝ, E) φ x = e.continuousLinearMapAt ℝ x :=
    (hasMFDerivAt_extChartAt_eq_triv hx_src).mfderiv
  ext w
  have hL : (mfderiv I 𝓘(ℝ, E) φ x) ((mfderiv 𝓘(ℝ, E) I φ.symm z) w) = w := by
    have h := congrArg (fun f ↦ f w) hcomp_id
    exact h
  rw [hφ_eq] at hL
  have hinv : ∀ u : TangentSpace I x, e.symmL ℝ x (e.continuousLinearMapAt ℝ x u) = u := fun u ↦ by
    rw [Trivialization.symmL_apply e hx_base, e.continuousLinearMapAt_apply_of_mem ℝ hx_base]
    exact e.symm_apply_apply_mk hx_base u
  have h2 := congrArg (e.symmL ℝ x) hL
  exact (hinv _).symm.trans h2

omit [FiniteDimensional ℝ E] in
/-- Derivative of the chart expression of a curve `γ` that is an integral curve of `v` at `t`. -/
private lemma hasDerivAt_extChartAt_comp_of_isMIntegralCurveAt [I.Boundaryless]
    {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {q : M} {t : ℝ}
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))))
    (hq : γ t ∈ (chartAt H q).source) :
    HasDerivAt (extChartAt I q ∘ γ)
      ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ (γ t) (v (γ t))) t := by
  have hcomp := (hasMFDerivAt_extChartAt_eq_triv hq).comp t hγ
  have hfd : HasFDerivAt (extChartAt I q ∘ γ)
      ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ (γ t) ∘L
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  simpa using hfd.hasDerivAt

omit [FiniteDimensional ℝ E] in
/-- Smoothness bootstrap in `E`: if `F : E → E` is `C^∞` on an open set `U`, and `α : ℝ → E`
maps an open set `J` into `U` and satisfies `α'(t) = F (α t)` on `J`, then `α` is `C^∞` on `J`. -/
private lemma contDiffOn_infty_of_ode {U : Set E} {J : Set ℝ} {F : E → E} {α : ℝ → E}
    (hJ : IsOpen J) (hF : ContDiffOn ℝ ∞ F U)
    (hmaps : MapsTo α J U) (hα : ∀ t ∈ J, HasDerivAt α (F (α t)) t) :
    ContDiffOn ℝ ∞ α J := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht ↦ (hα t ht).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hJ.uniqueDiffOn]
    refine ⟨fun t ht ↦ (hα t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hEq : EqOn (derivWithin α J) (F ∘ α) J := fun t ht ↦
      ((hα t ht).hasDerivWithinAt).derivWithin (hJ.uniqueDiffOn t ht)
    exact ((hF.of_le (by simp)).comp ih hmaps).congr hEq

omit [FiniteDimensional ℝ E] in
/-- **Every integral curve of a smooth vector field is smooth.** On a boundaryless `C^∞` manifold,
any global integral curve `γ : ℝ → M` of a `C^∞` vector field `v` is `C^∞`. -/
theorem contMDiff_of_isMIntegralCurve [I.Boundaryless]
    {v : (x : M) → TangentSpace I x} (hv : CMDiff ∞ (T% v))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) : ContMDiff 𝓘(ℝ) I ∞ γ := by
  intro t₀
  set q := γ t₀
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hopen : IsOpen (γ ⁻¹' (chartAt H q).source) :=
    (chartAt H q).open_source.preimage hγ_cont
  have ht₀ : t₀ ∈ γ ⁻¹' (chartAt H q).source := mem_chart_source H q
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀
  set J : Set ℝ := Metric.ball t₀ ε
  set F : E → E := fun y ↦ (e ⟨φ.symm y, v (φ.symm y)⟩).2
  have hF : ContDiffOn ℝ ∞ F φ.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    intro y hy
    have hysrc : φ.symm y ∈ e.baseSet := by
      simpa [φ, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using φ.map_target hy
    have htriv : CMDiffAt ∞ (fun x ↦ (e ⟨x, v x⟩).2) (φ.symm y) :=
      (e.contMDiffAt_section_iff hysrc).mp (hv (φ.symm y))
    have hsymm : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ φ.symm φ.target y :=
      contMDiffOn_extChartAt_symm q y hy
    exact htriv.comp_contMDiffWithinAt y hsymm
  have hmaps : MapsTo (φ ∘ γ) J φ.target := fun t ht ↦
    φ.map_source (by simpa [φ, extChartAt_source] using hball ht)
  have hode : ∀ t ∈ J, HasDerivAt (φ ∘ γ) (F ((φ ∘ γ) t)) t := by
    intro t ht
    have htsrc : γ t ∈ (chartAt H q).source := hball ht
    have htbase : γ t ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using htsrc
    have hinv : φ.symm (φ (γ t)) = γ t :=
      φ.left_inv (by simpa [φ, extChartAt_source] using htsrc)
    have h1 := hasDerivAt_extChartAt_comp_of_isMIntegralCurveAt (hγ t) htsrc
    rw [e.continuousLinearMapAt_apply_of_mem ℝ htbase] at h1
    dsimp only [F, Function.comp_apply]
    rw [hinv]
    exact h1
  have hα : ContDiffOn ℝ ∞ (φ ∘ γ) J := contDiffOn_infty_of_ode Metric.isOpen_ball hF hmaps hode
  have hα_at : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) ∞ (φ ∘ γ) t₀ :=
    (hα.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).contMDiffAt
  have hsymm_at : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ (γ t₀)) :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))
  refine (hsymm_at.comp t₀ hα_at).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with t ht
  exact (φ.left_inv (by simpa [φ, extChartAt_source] using hball ht)).symm

/-- **Global integral curves of nowhere-vanishing smooth vector fields are inextendible.**
If `v` is a smooth vector field with `v x ≠ 0` for all `x` and `γ : ℝ → M` is a global integral
curve of `v`, then `γ` converges to no point as `t → +∞` or as `t → -∞`. -/
theorem isInextendibleCurve_of_isMIntegralCurve_ne_zero [I.Boundaryless]
    {v : (x : M) → TangentSpace I x} (hv : CMDiff ∞ (T% v)) (hne : ∀ x : M, v x ≠ 0)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) : IsInextendibleCurve γ := by
  have no_top : ∀ {v' : (x : M) → TangentSpace I x} {γ' : ℝ → M},
      CMDiff ∞ (T% v') → (∀ x, v' x ≠ 0) → IsMIntegralCurve γ' v' →
      ¬ ∃ q : M, Tendsto γ' atTop (𝓝 q) := by
    rintro v' γ' hv' hne' hγ' ⟨q, hq⟩
    set φ := extChartAt I q
    set e := trivializationAt E (TangentSpace I) q
    have hqbase : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
    set w₀ : E := e.continuousLinearMapAt ℝ q (v' q)
    have hw₀ : w₀ ≠ 0 := by
      intro h0
      have hinj := (e.continuousLinearEquivAt ℝ q hqbase).injective
      apply hne' q
      apply hinj
      rw [map_zero]
      simpa [w₀, Trivialization.coe_continuousLinearEquivAt_eq e hqbase] using h0
    let b := Module.finBasis ℝ E
    have hex_i : ∃ i, b.repr w₀ i ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hw₀
      rw [← b.sum_repr w₀]
      simp [h0]
    obtain ⟨i, hi⟩ := hex_i
    let ℓ : E →L[ℝ] ℝ :=
      (if 0 < b.repr w₀ i then (1 : ℝ) else -1) • LinearMap.toContinuousLinearMap (b.coord i)
    have hpos : 0 < ℓ w₀ := by
      simp only [ℓ, smul_apply, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
        smul_eq_mul]
      split_ifs with h
      · linarith
      · have hlt : b.repr w₀ i < 0 := lt_of_le_of_ne (not_lt.mp h) hi
        linarith
    set c : ℝ := ℓ w₀ / 2
    have hc : 0 < c := half_pos hpos
    have hc_lt : c < ℓ w₀ := by dsimp [c]; linarith
    have hcont : ContinuousAt (fun x : M ↦ ℓ (e.continuousLinearMapAt ℝ x (v' x))) q := by
      have hsec : ContinuousAt (fun x ↦ (e ⟨x, v' x⟩).2) q :=
        ((e.contMDiffAt_section_iff hqbase).mp (hv' q)).continuousAt
      refine (ℓ.continuous.continuousAt.comp hsec).congr ?_
      filter_upwards [e.open_baseSet.mem_nhds hqbase] with x hx
      dsimp only [Function.comp_apply]
      rw [e.continuousLinearMapAt_apply_of_mem ℝ hx]
    have hU : {x : M | x ∈ (chartAt H q).source ∧
        c < ℓ (e.continuousLinearMapAt ℝ x (v' x))} ∈ 𝓝 q :=
      inter_mem (chart_source_mem_nhds H q) (hcont.eventually (lt_mem_nhds hc_lt))
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hq.eventually hU)
    have hgrow : ∀ t ≥ T, c * (t - T) ≤ ℓ (φ (γ' t)) - ℓ (φ (γ' T)) := by
      intro t ht
      have hd : ∀ s ∈ Icc T t, HasDerivAt (fun r ↦ ℓ (φ (γ' r)))
          (ℓ (e.continuousLinearMapAt ℝ (γ' s) (v' (γ' s)))) s := fun s hs ↦
        ℓ.hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_extChartAt_comp_of_isMIntegralCurveAt (hγ' s) (hT s hs.1).1)
      exact (convex_Icc T t).mul_sub_le_image_sub_of_le_deriv
        (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hd s (interior_subset hs)).deriv]; exact (hT s (interior_subset hs).1).2.le)
        T ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
    have hlim : Tendsto (fun t ↦ ℓ (φ (γ' t))) atTop (𝓝 (ℓ (φ q))) :=
      (ℓ.continuous.continuousAt.comp (continuousAt_extChartAt (I := I) q)).tendsto.comp hq
    have htop : Tendsto (fun t ↦ ℓ (φ (γ' t))) atTop atTop := by
      have h1 : Tendsto (fun t : ℝ ↦ ℓ (φ (γ' T)) + c * (t - T)) atTop atTop :=
        tendsto_atTop_add_const_left _ (ℓ (φ (γ' T)))
          ((tendsto_atTop_add_const_right _ (-T) tendsto_id).const_mul_atTop hc)
      exact tendsto_atTop_mono' atTop
        (eventually_atTop.mpr ⟨T, fun t ht ↦ by linarith [hgrow t ht]⟩) h1
    exact not_tendsto_nhds_of_tendsto_atTop htop _ hlim
  refine ⟨no_top hv hne hγ, ?_⟩
  rintro ⟨q, hq⟩
  have hneg_v : CMDiff ∞ (T% (fun x : M ↦ -v x)) := by
    intro x
    have h := (contMDiffAt_const (c := (-1 : ℝ))).smul_section (hv x)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    exact TotalSpace.ext rfl (by simp)
  have hneg_γ : IsMIntegralCurve (fun t ↦ γ (-t)) (fun x ↦ -v x) := fun t ↦ by
    have h1 := (hγ (-t)).comp t (hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_neg t).hasFDerivAt)
    refine h1.congr_mfderiv ?_
    ext
    change ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ (-t))) (toSpanSingleton ℝ (-1) (1 : ℝ))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (-v (γ (-t))) (1 : ℝ)
    simp
  exact no_top hneg_v (fun x ↦ neg_ne_zero.mpr (hne x)) hneg_γ
    ⟨q, hq.comp tendsto_neg_atTop_atBot⟩

/-! ### Complete smooth future-directed timelike vector field -/

variable (S : Spacetime I M)

/-- **Complete smooth future-directed timelike vector field.** Given a smooth exhaustion function
`f : M → ℝ`, scaling the time orientation `T` by `(1 + (df(T))²)^{-1/2}` produces a smooth
future-directed timelike vector field `V` satisfying `|df(V)| ≤ 1` everywhere. -/
def completeTimelikeField (f : M → ℝ) (x : M) : TangentSpace I x :=
  (Real.sqrt (1 + (mvfderiv I f x (S.timeOrientation x)) ^ 2))⁻¹ • S.timeOrientation x

theorem isFutureTimelike_completeTimelikeField (f : M → ℝ) (x : M) :
    S.IsFutureTimelike x (S.completeTimelikeField f x) := by
  have hpos : 0 < (Real.sqrt (1 + (mvfderiv I f x (S.timeOrientation x)) ^ 2))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  exact S.isFutureTimelike_smul hpos (S.isFutureTimelike_timeOrientation x)

theorem completeTimelikeField_ne_zero (f : M → ℝ) (x : M) :
    S.completeTimelikeField f x ≠ 0 :=
  (S.isFutureTimelike_completeTimelikeField f x).1.ne_zero S

theorem abs_mvfderiv_completeTimelikeField_le_one (f : M → ℝ) (x : M) :
    |mvfderiv I f x (S.completeTimelikeField f x)| ≤ 1 := by
  set d : ℝ := mvfderiv I f x (S.timeOrientation x)
  have hsq_pos : 0 < 1 + d ^ 2 := by positivity
  have hrt_pos : 0 < Real.sqrt (1 + d ^ 2) := Real.sqrt_pos.mpr hsq_pos
  rw [completeTimelikeField, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hrt_pos,
    inv_mul_le_iff₀ hrt_pos, mul_one, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

theorem contMDiff_completeTimelikeField {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    CMDiff ∞ (T% (S.completeTimelikeField f)) := by
  intro x₀
  have hd : CMDiffAt ∞ (fun x : M ↦ mvfderiv I f x (S.timeOrientation x)) x₀ :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).contMDiffAt.comp x₀
      (((hf x₀).mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
        (S.timeOrientation_contMDiff x₀) (hf x₀))
  have hsum : CMDiffAt ∞ (fun x : M ↦ (1 : ℝ) + (mvfderiv I f x (S.timeOrientation x)) ^ 2) x₀ :=
    contMDiffAt_const.add (hd.pow 2)
  have hpos : (1 : ℝ) + (mvfderiv I f x₀ (S.timeOrientation x₀)) ^ 2 ≠ 0 := by positivity
  have hsqrt_fn : ContDiffAt ℝ ∞ Real.sqrt
      ((1 : ℝ) + (mvfderiv I f x₀ (S.timeOrientation x₀)) ^ 2) :=
    (Real.contDiffAt_rpow_const_of_ne (p := (1 / 2 : ℝ)) hpos).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ Real.sqrt_eq_rpow r)
  have hsqrt : CMDiffAt ∞
      (fun x : M ↦ Real.sqrt ((1 : ℝ) + (mvfderiv I f x (S.timeOrientation x)) ^ 2)) x₀ :=
    hsqrt_fn.contMDiffAt.comp x₀ hsum
  have hrt_ne : Real.sqrt ((1 : ℝ) + (mvfderiv I f x₀ (S.timeOrientation x₀)) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hinv : CMDiffAt ∞
      (fun x : M ↦ (Real.sqrt ((1 : ℝ) + (mvfderiv I f x (S.timeOrientation x)) ^ 2))⁻¹) x₀ :=
    (contDiffAt_id.inv hrt_ne).contMDiffAt.comp x₀ hsqrt
  exact hinv.smul_section (S.timeOrientation_contMDiff x₀)

/-- Every maximal integral curve of `completeTimelikeField S f` is defined on all of `ℝ` when `f`
is a smooth exhaustion function. -/
theorem maximalMIntegralCurveDomain_completeTimelikeField_eq_univ [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c)) (p : M) :
    maximalMIntegralCurveDomain (S.completeTimelikeField f) p = univ := by
  set V := S.completeTimelikeField f
  have hV : CMDiff 1 (T% V) := (S.contMDiff_completeTimelikeField hf).of_le (by simp)
  set J := maximalMIntegralCurveDomain V p
  set γ := maximalMIntegralCurve V p
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalMIntegralCurveDomain_of_contMDiffAt (hV p)
  have hJopen : IsOpen J := isOpen_maximalMIntegralCurveDomain V p
  have hJord : J.OrdConnected := ordConnected_maximalMIntegralCurveDomain V p
  have hγ : IsMIntegralCurveOn γ V J := isMIntegralCurveOn_maximalMIntegralCurve hV p
  have hγ0 : γ 0 = p := maximalMIntegralCurve_zero V p
  -- Along `γ`, `|d/dt (f (γ t))| ≤ 1`, so `|f (γ t) - f p| ≤ |t|`.
  have hderiv : ∀ t ∈ J, HasDerivAt (f ∘ γ) (mvfderiv I f (γ t) (V (γ t))) t := by
    intro t ht
    have hγt := (hγ t ht).hasMFDerivAt (hJopen.mem_nhds ht)
    have hft := ((hf (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hfd : HasFDerivAt (f ∘ γ)
        (mvfderiv I f (γ t) ∘L ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t)))) t :=
      hasMFDerivAt_iff_hasFDerivAt.mp (hft.comp t hγt)
    simpa using hfd.hasDerivAt
  have hbound : ∀ t ∈ J, f (γ t) ≤ f p + |t| := by
    intro t ht
    have hsub : Icc (min 0 t) (max 0 t) ⊆ J :=
      hJord.out (by rcases min_choice 0 t with h | h <;> rw [h] <;> assumption)
        (by rcases max_choice 0 t with h | h <;> rw [h] <;> assumption)
    have hnorm : ‖(f ∘ γ) t - (f ∘ γ) 0‖ ≤ 1 * ‖t - 0‖ :=
      (convex_Icc (min 0 t) (max 0 t)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hderiv s (hsub hs)).hasDerivWithinAt)
        (fun s hs ↦ by
          simpa [Real.norm_eq_abs] using S.abs_mvfderiv_completeTimelikeField_le_one f (γ s))
        ⟨min_le_left 0 t, le_max_left 0 t⟩ ⟨min_le_right 0 t, le_max_right 0 t⟩
    simp only [Function.comp_apply, hγ0, sub_zero, one_mul, Real.norm_eq_abs] at hnorm
    linarith [le_abs_self (f (γ t) - f p)]
  have hnot_above : ¬ BddAbove J := by
    rintro ⟨B, hB⟩
    obtain ⟨t, htJ, ht0, hnot⟩ :=
      exists_ge_maximalMIntegralCurve_notMem_of_bddAbove hV (hexh (f p + max B 0)) ⟨B, hB⟩ h0
    apply hnot
    change f (γ t) ≤ f p + max B 0
    have hle := hbound t htJ
    rw [abs_of_nonneg ht0] at hle
    linarith [hB htJ, le_max_left B 0]
  have hnot_below : ¬ BddBelow J := by
    rintro ⟨B, hB⟩
    obtain ⟨t, htJ, ht0, hnot⟩ :=
      exists_le_maximalMIntegralCurve_notMem_of_bddBelow hV (hexh (f p + max (-B) 0)) ⟨B, hB⟩ h0
    apply hnot
    change f (γ t) ≤ f p + max (-B) 0
    have hle := hbound t htJ
    rw [abs_of_nonpos ht0] at hle
    linarith [hB htJ, le_max_left (-B) 0]
  refine eq_univ_of_forall fun t ↦ ?_
  rw [not_bddAbove_iff] at hnot_above
  rw [not_bddBelow_iff] at hnot_below
  obtain ⟨b, hbJ, htb⟩ := hnot_above t
  obtain ⟨a, haJ, hat⟩ := hnot_below t
  exact hJord.out haJ hbJ ⟨hat.le, htb.le⟩

theorem isMIntegralCurve_completeTimelikeField [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c)) (p : M) :
    IsMIntegralCurve (maximalMIntegralCurve (S.completeTimelikeField f) p)
      (S.completeTimelikeField f) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn,
    ← S.maximalMIntegralCurveDomain_completeTimelikeField_eq_univ hf hexh p]
  exact isMIntegralCurveOn_maximalMIntegralCurve
    ((S.contMDiff_completeTimelikeField hf).of_le (by simp)) p

theorem isFutureTimelikeCurve_completeTimelikeField [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c)) (p : M) :
    S.IsFutureTimelikeCurve (maximalMIntegralCurve (S.completeTimelikeField f) p) := by
  have hint := S.isMIntegralCurve_completeTimelikeField hf hexh p
  have hsmooth := contMDiff_of_isMIntegralCurve (S.contMDiff_completeTimelikeField hf) hint
  refine ⟨hsmooth.continuous, ∅, fun _ _ ↦ by simp, fun a b hab _ ↦ ⟨hsmooth.contMDiffOn, ?_⟩⟩
  intro t ht
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) t :=
    (uniqueDiffOn_Icc hab t ht).uniqueMDiffWithinAt
  rw [(hint t).hasMFDerivWithinAt.mfderivWithin hu]
  have h1 : (((1 : ℝ →L[ℝ] ℝ).smulRight
      (S.completeTimelikeField f (maximalMIntegralCurve (S.completeTimelikeField f) p t)))
      (1 : ℝ)) =
      S.completeTimelikeField f (maximalMIntegralCurve (S.completeTimelikeField f) p t) := by
    simp
  exact h1.symm ▸ S.isFutureTimelike_completeTimelikeField f
    (maximalMIntegralCurve (S.completeTimelikeField f) p t)

theorem isInextendibleCurve_completeTimelikeField [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c)) (p : M) :
    IsInextendibleCurve (maximalMIntegralCurve (S.completeTimelikeField f) p) :=
  isInextendibleCurve_of_isMIntegralCurve_ne_zero (S.contMDiff_completeTimelikeField hf)
    (S.completeTimelikeField_ne_zero f) (S.isMIntegralCurve_completeTimelikeField hf hexh p)

/-! ### Piecewise smooth future-directed timelike curves on compact intervals and `I⁺` / `I⁻` -/

/-- **Piecewise smooth future-directed timelike curve on `[a, b]`.** The curve `γ : ℝ → M` is
continuous on `[a, b]` with `a < b`, and there is a set `B` meeting `[a, b]` finitely often such
that on every subinterval `[c, d] ⊆ [a, b]` with `(c, d)` disjoint from `B`, `γ` is `C^∞` on
`[c, d]` and has future-directed timelike velocity (one-sided at endpoints) at every
`t ∈ [c, d]`. -/
def IsFutureTimelikeCurveOn (γ : ℝ → M) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Icc a b) ∧ ∃ B : Set ℝ, (B ∩ Icc a b).Finite ∧
    ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → Disjoint (Ioo c d) B →
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc c d) ∧
        ∀ t ∈ Icc c d, S.IsFutureTimelike (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t (1 : ℝ))

/-- **Chronological precedence `x ≪ y`.** There is a piecewise smooth future-directed timelike
curve from `x` to `y`. -/
def ChronologicallyPrecedes (x y : M) : Prop :=
  ∃ (γ : ℝ → M) (a b : ℝ), γ a = x ∧ γ b = y ∧ S.IsFutureTimelikeCurveOn γ a b

/-- **Chronological future `I⁺(A)`.** All points reachable from some `x ∈ A` by a piecewise smooth
future-directed timelike curve. -/
def chronologicalFuture (A : Set M) : Set M :=
  {y : M | ∃ x ∈ A, S.ChronologicallyPrecedes x y}

/-- **Chronological past `I⁻(A)`.** All points from which some `y ∈ A` is reachable by a piecewise
smooth future-directed timelike curve. -/
def chronologicalPast (A : Set M) : Set M :=
  {x : M | ∃ y ∈ A, S.ChronologicallyPrecedes x y}

/-- Restricting a piecewise smooth future-directed timelike curve to a smaller compact interval. -/
theorem IsFutureTimelikeCurveOn.mono {S : Spacetime I M} {γ : ℝ → M} {a b a' b' : ℝ}
    (hγ : S.IsFutureTimelikeCurveOn γ a b) (ha : a ≤ a') (hab' : a' < b') (hb : b' ≤ b) :
    S.IsFutureTimelikeCurveOn γ a' b' := by
  obtain ⟨_, hcont, B, hBfin, hpiece⟩ := hγ
  refine ⟨hab', hcont.mono (Icc_subset_Icc ha hb), B,
    hBfin.subset (inter_subset_inter_right B (Icc_subset_Icc ha hb)),
    fun c d hc hcd hd hdisj ↦ hpiece c d (ha.trans hc) hcd (hd.trans hb) hdisj⟩

/-- A global `IsFutureTimelikeCurve` restricts to `IsFutureTimelikeCurveOn` on any `[a, b]` with
`a < b`. -/
theorem IsFutureTimelikeCurve.on_Icc {S : Spacetime I M} {γ : ℝ → M}
    (hγ : S.IsFutureTimelikeCurve γ) {a b : ℝ} (hab : a < b) :
    S.IsFutureTimelikeCurveOn γ a b := by
  obtain ⟨hcont, B, hBfin, hpiece⟩ := hγ
  exact ⟨hab, hcont.continuousOn, B, hBfin a b, fun c d _ hcd _ hdisj ↦ hpiece c d hcd hdisj⟩

/-- Shift a piecewise smooth future-directed timelike curve in parameter time. -/
theorem IsFutureTimelikeCurveOn.comp_add {S : Spacetime I M} {γ : ℝ → M} {a b : ℝ}
    (hγ : S.IsFutureTimelikeCurveOn γ a b) (s : ℝ) :
    S.IsFutureTimelikeCurveOn (fun t ↦ γ (t + s)) (a - s) (b - s) := by
  obtain ⟨hab, hcont, B, hBfin, hpiece⟩ := hγ
  refine ⟨by linarith, hcont.comp (continuous_id.add (continuous_const (y := s))).continuousOn
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩),
    (· + s) ⁻¹' B, ?_, ?_⟩
  · have himg : (· + s) '' (((· + s) ⁻¹' B) ∩ Icc (a - s) (b - s)) ⊆ B ∩ Icc a b := by
      rintro _ ⟨t, ⟨htB, ht1, ht2⟩, rfl⟩
      exact ⟨htB, by linarith, by linarith⟩
    exact (hBfin.subset himg).of_finite_image (add_left_injective s).injOn
  · intro c d hc hcd hd hdisj
    have hdisj' : Disjoint (Ioo (c + s) (d + s)) B := Set.disjoint_left.mpr fun u hu huB ↦
      Set.disjoint_left.mp hdisj
        (show u - s ∈ Ioo c d from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (by simpa [sub_add_cancel] using huB)
    obtain ⟨hsm, hfut⟩ := hpiece (c + s) (d + s) (by linarith) (by linarith) (by linarith) hdisj'
    have hmaps : MapsTo (fun t : ℝ ↦ t + s) (Icc c d) (Icc (c + s) (d + s)) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hsm.comp (contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)).contMDiffOn
      hmaps, fun t ht ↦ ?_⟩
    have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc (c + s) (d + s)) (t + s) :=
      hsm.mdifferentiableOn (by simp) (t + s) (hmaps ht)
    have hshift : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ r + s) (Icc c d) t
        (ContinuousLinearMap.id ℝ ℝ) := by
      have h1 := hasMFDerivAt_iff_hasFDerivAt.mpr ((hasDerivAt_id t).add_const s).hasFDerivAt
      refine h1.hasMFDerivWithinAt.congr_mfderiv ?_
      ext; simp
    have hcomp := hmd.hasMFDerivWithinAt.comp t hshift (show Icc c d ⊆ (fun r ↦ r + s) ⁻¹'
      Icc (c + s) (d + s) from hmaps)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc c d) t :=
      (uniqueDiffOn_Icc hcd t ht).uniqueMDiffWithinAt
    change S.IsFutureTimelike ((γ ∘ fun r ↦ r + s) t)
      (mfderivWithin 𝓘(ℝ, ℝ) I (γ ∘ fun r ↦ r + s) (Icc c d) t (1 : ℝ))
    rw [hcomp.mfderivWithin hu]
    exact hfut (t + s) (hmaps ht)

/-- Concatenation of two piecewise smooth future-directed timelike curves meeting at a common
endpoint. -/
theorem IsFutureTimelikeCurveOn.trans {S : Spacetime I M} {γ₁ γ₂ : ℝ → M} {a b c : ℝ}
    (h₁ : S.IsFutureTimelikeCurveOn γ₁ a b) (h₂ : S.IsFutureTimelikeCurveOn γ₂ b c)
    (heq : γ₁ b = γ₂ b) :
    S.IsFutureTimelikeCurveOn (Iic b |>.piecewise γ₁ γ₂) a c := by
  obtain ⟨hab, hc₁, B₁, hB₁, hp₁⟩ := h₁
  obtain ⟨hbc, hc₂, B₂, hB₂, hp₂⟩ := h₂
  set γ := (Iic b).piecewise γ₁ γ₂
  have hcont : ContinuousOn γ (Icc a c) := by
    have hunion : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc hab.le hbc.le).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hc₁.congr fun t ht ↦ by simp [γ, ht.2]
    · refine hc₂.congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · simp [γ, heq]
      · simp [γ, not_le.mpr hlt]
  refine ⟨hab.trans hbc, hcont, (B₁ ∩ Icc a b) ∪ (B₂ ∩ Icc b c) ∪ {b},
    ((hB₁.union hB₂).union (finite_singleton b)).subset inter_subset_left, ?_⟩
  intro d₁ d₂ hd₁ hd₁₂ hd₂ hdisj
  have hbnot : b ∉ Ioo d₁ d₂ := fun hb ↦
    Set.disjoint_left.mp hdisj hb (Or.inr rfl)
  rcases le_or_gt d₂ b with hd2b | hbd2
  · have hEq : EqOn γ γ₁ (Icc d₁ d₂) := fun t ht ↦ by
      simp [γ, ht.2.trans hd2b]
    have hdisj₁ : Disjoint (Ioo d₁ d₂) B₁ := Set.disjoint_left.mpr fun t ht htB ↦
      Set.disjoint_left.mp hdisj ht
        (Or.inl (Or.inl ⟨htB, hd₁.trans ht.1.le, ht.2.le.trans hd2b⟩))
    obtain ⟨hsm, hfut⟩ := hp₁ d₁ d₂ hd₁ hd₁₂ hd2b hdisj₁
    refine ⟨hsm.congr hEq, fun t ht ↦ ?_⟩
    rw [mfderivWithin_congr_of_mem hEq ht, hEq ht]
    exact hfut t ht
  · have hbd1 : b ≤ d₁ := by
      by_contra hlt
      push Not at hlt
      exact hbnot ⟨hlt, hbd2⟩
    have hEq : EqOn γ γ₂ (Icc d₁ d₂) := fun t ht ↦ by
      rcases eq_or_lt_of_le (hbd1.trans ht.1) with rfl | hlt
      · simp [γ, heq]
      · simp [γ, not_le.mpr hlt]
    have hdisj₂ : Disjoint (Ioo d₁ d₂) B₂ := Set.disjoint_left.mpr fun t ht htB ↦
      Set.disjoint_left.mp hdisj ht
        (Or.inl (Or.inr ⟨htB, hbd1.trans ht.1.le, ht.2.le.trans hd₂⟩))
    obtain ⟨hsm, hfut⟩ := hp₂ d₁ d₂ hbd1 hd₁₂ hd₂ hdisj₂
    refine ⟨hsm.congr hEq, fun t ht ↦ ?_⟩
    rw [mfderivWithin_congr_of_mem hEq ht, hEq ht]
    exact hfut t ht

/-- Transitivity of chronological precedence `x ≪ y ≪ z → x ≪ z`. -/
theorem ChronologicallyPrecedes.trans {S : Spacetime I M} {x y z : M}
    (h₁ : S.ChronologicallyPrecedes x y) (h₂ : S.ChronologicallyPrecedes y z) :
    S.ChronologicallyPrecedes x z := by
  obtain ⟨γ₁, a₁, b₁, ha₁, hb₁, hγ₁⟩ := h₁
  obtain ⟨γ₂, a₂, b₂, ha₂, hb₂, hγ₂⟩ := h₂
  let γ₂' : ℝ → M := fun t ↦ γ₂ (t + (a₂ - b₁))
  have hγ₂' : S.IsFutureTimelikeCurveOn γ₂' b₁ (b₁ + (b₂ - a₂)) := by
    have h := hγ₂.comp_add (a₂ - b₁)
    convert h using 1 <;> ring
  have hmeet : γ₁ b₁ = γ₂' b₁ := by
    simp [γ₂', hb₁, ha₂]
  refine ⟨(Iic b₁).piecewise γ₁ γ₂', a₁, b₁ + (b₂ - a₂), ?_, ?_, hγ₁.trans hγ₂' hmeet⟩
  · simp [Set.piecewise, hγ₁.1.le, ha₁]
  · have hgt : b₁ < b₁ + (b₂ - a₂) := by linarith [hγ₂.1]
    have hring : b₁ + (b₂ - a₂) + (a₂ - b₁) = b₂ := by ring
    simp only [Set.piecewise, mem_Iic, not_le.mpr hgt, ↓reduceIte, γ₂', hring, hb₂]

/-- Shifted complete timelike flow curves are globally smooth with future-directed timelike
velocity at every time. -/
private lemma smooth_shifted_completeTimelikeFlow [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    (p : M) (s : ℝ) :
    ContMDiff 𝓘(ℝ) I ∞ (fun t ↦ maximalMFlow (S.completeTimelikeField f) (t - s, p)) ∧
      ∀ c d : ℝ, c < d → ∀ t ∈ Icc c d,
        S.IsFutureTimelike (maximalMFlow (S.completeTimelikeField f) (t - s, p))
          (mfderivWithin 𝓘(ℝ, ℝ) I
            (fun r ↦ maximalMFlow (S.completeTimelikeField f) (r - s, p)) (Icc c d) t (1 : ℝ)) := by
  set V := S.completeTimelikeField f
  have hint := S.isMIntegralCurve_completeTimelikeField hf hexh p
  have hsm := contMDiff_of_isMIntegralCurve (S.contMDiff_completeTimelikeField hf) hint
  refine ⟨hsm.comp (contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const)),
    fun c d hcd t ht ↦ ?_⟩
  have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ r - s) t
      (ContinuousLinearMap.id ℝ ℝ) := by
    have h := hasMFDerivAt_iff_hasFDerivAt.mpr ((hasDerivAt_id t).sub_const s).hasFDerivAt
    refine h.congr_mfderiv ?_
    ext; simp
  have h1 := (hint (t - s)).comp t hshift
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc c d) t :=
    (uniqueDiffOn_Icc hcd t ht).uniqueMDiffWithinAt
  change S.IsFutureTimelike ((maximalMIntegralCurve V p ∘ fun r ↦ r - s) t)
    (mfderivWithin 𝓘(ℝ, ℝ) I (maximalMIntegralCurve V p ∘ fun r ↦ r - s) (Icc c d) t (1 : ℝ))
  rw [h1.hasMFDerivWithinAt.mfderivWithin hu]
  have heval : (((1 : ℝ →L[ℝ] ℝ).smulRight (V (maximalMIntegralCurve V p (t - s)))).comp
      (ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ) = V (maximalMIntegralCurve V p (t - s)) := by
    simp
  exact heval.symm ▸ S.isFutureTimelike_completeTimelikeField f (maximalMFlow V (t - s, p))

/-- Extending a piecewise smooth future-directed timelike curve on `[a, b]` by the complete
timelike flow at both ends produces an inextendible global `IsFutureTimelikeCurve` agreeing with
`γ` on `[a, b]`. -/
theorem exists_inextendible_extension_of_isFutureTimelikeCurveOn [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {γ : ℝ → M} {a b : ℝ} (hγ : S.IsFutureTimelikeCurveOn γ a b) :
    ∃ η : ℝ → M, EqOn η γ (Icc a b) ∧
      (∀ t ≤ a, η t = maximalMFlow (S.completeTimelikeField f) (t - a, γ a)) ∧
      (∀ t ≥ b, η t = maximalMFlow (S.completeTimelikeField f) (t - b, γ b)) ∧
      S.IsFutureTimelikeCurve η ∧ IsInextendibleCurve η := by
  set V := S.completeTimelikeField f
  set γL : ℝ → M := fun t ↦ maximalMFlow V (t - a, γ a)
  set γR : ℝ → M := fun t ↦ maximalMFlow V (t - b, γ b)
  set η : ℝ → M := fun t ↦ if t ≤ a then γL t else if t ≤ b then γ t else γR t
  obtain ⟨hγL_sm, hγL_fut⟩ := S.smooth_shifted_completeTimelikeFlow hf hexh (γ a) a
  obtain ⟨hγR_sm, hγR_fut⟩ := S.smooth_shifted_completeTimelikeFlow hf hexh (γ b) b
  obtain ⟨hab, hγcont, B, hBfin, hγpiece⟩ := hγ
  have hγLa : γL a = γ a := by simp [γL]
  have hγRb : γR b = γ b := by simp [γR]
  have hη_Icc : EqOn η γ (Icc a b) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [η, hγLa]
    · simp [η, not_le.mpr hlt, ht.2]
  have hη_le : ∀ t ≤ a, η t = γL t := fun t ht ↦ by simp [η, ht]
  have hη_ge : ∀ t ≥ b, η t = γR t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [η, not_le.mpr hab, hγRb]
    · simp [η, not_le.mpr (hab.trans hlt), not_le.mpr hlt]
  have hη_cont : Continuous η := by
    rw [← continuousOn_univ]
    have huniv : (univ : Set ℝ) = Iic a ∪ (Icc a b ∪ Ici b) := by
      ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
      rcases le_or_gt t a with h | h
      · exact Or.inl h
      · rcases le_or_gt t b with h' | h'
        · exact Or.inr (Or.inl ⟨h.le, h'⟩)
        · exact Or.inr (Or.inr h'.le)
    rw [huniv]
    refine ContinuousOn.union_of_isClosed
      (hγL_sm.continuous.continuousOn.congr fun t ht ↦ hη_le t ht)
      (ContinuousOn.union_of_isClosed (hγcont.congr hη_Icc)
        (hγR_sm.continuous.continuousOn.congr fun t ht ↦ hη_ge t ht) isClosed_Icc isClosed_Ici)
      isClosed_Iic (isClosed_Icc.union isClosed_Ici)
  have hη_curve : S.IsFutureTimelikeCurve η := by
    refine ⟨hη_cont, (B ∩ Icc a b) ∪ {a, b}, ?_, ?_⟩
    · intro c d
      exact (hBfin.union (Set.toFinite {a, b})).subset inter_subset_left
    · intro c d hcd hdisj
      have ha_not : a ∉ Ioo c d := fun h ↦ Set.disjoint_left.mp hdisj h (Or.inr (Or.inl rfl))
      have hb_not : b ∉ Ioo c d := fun h ↦ Set.disjoint_left.mp hdisj h (Or.inr (Or.inr rfl))
      rcases le_or_gt d a with hda | had
      · have hEq : EqOn η γL (Icc c d) := fun t ht ↦ hη_le t (ht.2.trans hda)
        refine ⟨hγL_sm.contMDiffOn.congr hEq, fun t ht ↦ ?_⟩
        rw [mfderivWithin_congr_of_mem hEq ht, hEq ht]
        exact hγL_fut c d hcd t ht
      · have hac : a ≤ c := by
          by_contra hlt
          push Not at hlt
          exact ha_not ⟨hlt, had⟩
        rcases le_or_gt d b with hdb | hbd
        · have hEq : EqOn η γ (Icc c d) := fun t ht ↦
            hη_Icc ⟨hac.trans ht.1, ht.2.trans hdb⟩
          have hdisjB : Disjoint (Ioo c d) B := Set.disjoint_left.mpr fun t ht htB ↦
            Set.disjoint_left.mp hdisj ht
              (Or.inl ⟨htB, hac.trans ht.1.le, ht.2.le.trans hdb⟩)
          obtain ⟨hsm, hfut⟩ := hγpiece c d hac hcd hdb hdisjB
          refine ⟨hsm.congr hEq, fun t ht ↦ ?_⟩
          rw [mfderivWithin_congr_of_mem hEq ht, hEq ht]
          exact hfut t ht
        · have hbc : b ≤ c := by
            by_contra hlt
            push Not at hlt
            exact hb_not ⟨hlt, hbd⟩
          have hEq : EqOn η γR (Icc c d) := fun t ht ↦ hη_ge t (hbc.trans ht.1)
          refine ⟨hγR_sm.contMDiffOn.congr hEq, fun t ht ↦ ?_⟩
          rw [mfderivWithin_congr_of_mem hEq ht, hEq ht]
          exact hγR_fut c d hcd t ht
  refine ⟨η, hη_Icc, hη_le, hη_ge, hη_curve, ?_⟩
  constructor
  · rintro ⟨p, hp⟩
    have hR := (S.isInextendibleCurve_completeTimelikeField hf hexh (γ b)).1
    apply hR
    refine ⟨p, ?_⟩
    have hshift : Tendsto (fun t ↦ η (t + b)) atTop (𝓝 p) :=
      hp.comp (tendsto_atTop_add_const_right _ b tendsto_id)
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [γR, maximalMFlow_apply] using hη_ge (t + b) (by linarith)
  · rintro ⟨p, hp⟩
    have hL := (S.isInextendibleCurve_completeTimelikeField hf hexh (γ a)).2
    apply hL
    refine ⟨p, ?_⟩
    have hshift : Tendsto (fun t ↦ η (t + a)) atBot (𝓝 p) :=
      hp.comp (tendsto_atBot_add_const_right _ a tendsto_id)
    refine hshift.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    simpa [γL, maximalMFlow_apply] using hη_le (t + a) (by linarith)

/-- **Chronology from a Cauchy hypersurface.** No spacetime with a Cauchy hypersurface contains a
closed piecewise smooth future-directed timelike curve (`¬ x ≪ x`). -/
theorem not_chronologicallyPrecedes_self [T2Space M] [I.Boundaryless]
    {C : Set M} (hC : S.IsCauchyHypersurface C) (x : M) :
    ¬ S.ChronologicallyPrecedes x x := by
  rintro ⟨γ, a, b, ha, hb, hγ⟩
  set P : ℝ := b - a
  have hP : 0 < P := sub_pos.mpr hγ.1
  set α : ℝ → M := fun t ↦ γ (t + a)
  have hα : S.IsFutureTimelikeCurveOn α 0 P := by
    have h := hγ.comp_add a
    convert h using 1; ring
  have hα0 : α 0 = x := by simp [α, ha]
  have hαP : α P = x := by simp [α, P, hb]
  obtain ⟨_, hαcont, B, hBfin, hαpiece⟩ := hα
  -- Find `δ ∈ (0, P)` with `α δ ≠ x`.
  have hex_ne : ∃ δ ∈ Ioo 0 P, α δ ≠ x := by
    have hB0 : ((B ∩ Icc 0 P) \ {0}).Finite := hBfin.sdiff
    have h0not : (0 : ℝ) ∉ (B ∩ Icc 0 P) \ {0} := fun h ↦ h.2 rfl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (hB0.isClosed.isOpen_compl.mem_nhds h0not)
    set d : ℝ := min (ε / 2) P
    have hd : 0 < d := lt_min (half_pos hε) hP
    have hdisj : Disjoint (Ioo 0 d) B := Set.disjoint_left.mpr fun u hu huB ↦ by
      have hu1 : u ∈ (B ∩ Icc 0 P) \ {0} :=
        ⟨⟨huB, hu.1.le, hu.2.le.trans (min_le_right _ _)⟩, hu.1.ne'⟩
      have hu2 : u ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
        exact hu.2.trans_le ((min_le_left _ _).trans (by linarith))
      exact hball hu2 hu1
    obtain ⟨_, hfut⟩ := hαpiece 0 d le_rfl hd (min_le_right _ _) hdisj
    have hvel_ne : mfderivWithin 𝓘(ℝ, ℝ) I α (Icc 0 d) 0 (1 : ℝ) ≠ 0 :=
      (hfut 0 ⟨le_rfl, hd.le⟩).1.ne_zero S
    by_contra hconst
    push Not at hconst
    have hEq : EqOn α (fun _ ↦ x) (Icc 0 d) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | h0t
      · exact hα0
      · rcases eq_or_lt_of_le ht.2 with rfl | htd
        · by_cases hdP : d = P
          · rw [hdP]; exact hαP
          · exact hconst d ⟨hd, lt_of_le_of_ne (min_le_right _ _) hdP⟩
        · exact hconst t ⟨h0t, htd.trans_le (min_le_right _ _)⟩
    have hmf : mfderivWithin 𝓘(ℝ, ℝ) I α (Icc 0 d) 0 =
        mfderivWithin 𝓘(ℝ, ℝ) I (fun _ : ℝ ↦ x) (Icc 0 d) 0 :=
      mfderivWithin_congr_of_mem hEq (show (0 : ℝ) ∈ Icc 0 d from ⟨le_rfl, hd.le⟩)
    have hconst : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun _ : ℝ ↦ x) (Icc 0 d) 0 0 :=
      ⟨continuousWithinAt_const, by simp [Function.comp_def, hasFDerivWithinAt_const]⟩
    have hzero : mfderivWithin 𝓘(ℝ, ℝ) I (fun _ : ℝ ↦ x) (Icc 0 d) 0 = 0 :=
      hconst.mfderivWithin ((uniqueDiffOn_Icc hd 0 ⟨le_rfl, hd.le⟩).uniqueMDiffWithinAt)
    rw [hmf, hzero] at hvel_ne
    exact hvel_ne rfl
  obtain ⟨δ, hδ, hαδ⟩ := hex_ne
  -- Periodically repeat `α` on `ℝ`.
  set β : ℝ → M := fun t ↦ α (t - (⌊t / P⌋ : ℝ) * P)
  have hβ_per : ∀ t : ℝ, β (t + P) = β t := fun t ↦ by
    have hfl : ⌊(t + P) / P⌋ = ⌊t / P⌋ + 1 := by
      rw [add_div, div_self hP.ne', Int.floor_add_one]
    simp only [β, hfl, Int.cast_add, Int.cast_one]
    congr 1; ring
  have hβ_on : ∀ n : ℤ, ∀ t ∈ Icc ((n : ℝ) * P) (((n + 1 : ℤ) : ℝ) * P),
      β t = α (t - (n : ℝ) * P) := by
    intro n t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : ⌊(((n + 1 : ℤ) : ℝ) * P) / P⌋ = n + 1 := by
        rw [mul_div_cancel_right₀ _ hP.ne', Int.floor_intCast]
      have hsub1 : ((n + 1 : ℤ) : ℝ) * P - ((n + 1 : ℤ) : ℝ) * P = 0 := sub_self _
      have hsub2 : ((n + 1 : ℤ) : ℝ) * P - (n : ℝ) * P = P := by push_cast; ring
      simp only [β, hfl, hsub1, hsub2, hα0, hαP]
    · have hfl : ⌊t / P⌋ = n := by
        rw [Int.floor_eq_iff, le_div_iff₀ hP, div_lt_iff₀ hP]
        exact ⟨ht.1, by push_cast at hlt; linarith⟩
      simp [β, hfl]
  have hβ_cont : Continuous β := by
    rw [continuous_iff_continuousAt]
    intro t
    set n : ℤ := ⌊t / P⌋
    have hn_lo : (n : ℝ) * P ≤ t := by
      have := Int.floor_le (t / P); rwa [le_div_iff₀ hP] at this
    have hn_hi : t < ((n + 1 : ℤ) : ℝ) * P := by
      have := Int.lt_floor_add_one (t / P); push_cast; rwa [div_lt_iff₀ hP] at this
    have hnhds : Icc (((n - 1 : ℤ) : ℝ) * P) (((n + 1 : ℤ) : ℝ) * P) ∈ 𝓝 t :=
      Icc_mem_nhds (by push_cast; linarith) hn_hi
    have hcont_on : ContinuousOn β (Icc (((n - 1 : ℤ) : ℝ) * P) (((n + 1 : ℤ) : ℝ) * P)) := by
      have hu : Icc (((n - 1 : ℤ) : ℝ) * P) (((n + 1 : ℤ) : ℝ) * P) =
          Icc (((n - 1 : ℤ) : ℝ) * P) ((n : ℝ) * P) ∪
            Icc ((n : ℝ) * P) (((n + 1 : ℤ) : ℝ) * P) :=
        (Icc_union_Icc_eq_Icc (by push_cast; linarith) (by push_cast; linarith)).symm
      rw [hu]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine (hαcont.comp (continuous_sub_right (((n - 1 : ℤ) : ℝ) * P)).continuousOn
            (fun u hu ↦ ⟨by linarith [hu.1], by push_cast at hu ⊢; linarith [hu.2]⟩)).congr ?_
        intro u hu
        have h := hβ_on (n - 1) u ⟨hu.1, by push_cast; simpa using hu.2⟩
        simpa using h
      · refine (hαcont.comp (continuous_sub_right ((n : ℝ) * P)).continuousOn
            (fun u hu ↦ ⟨by linarith [hu.1], by push_cast at hu ⊢; linarith [hu.2]⟩)).congr ?_
        intro u hu
        exact hβ_on n u hu
    exact hcont_on.continuousAt hnhds
  set B_per : Set ℝ := ⋃ n : ℤ, (fun u ↦ u + (n : ℝ) * P) '' ((B ∩ Icc 0 P) ∪ {0, P})
  have hβ_curve : S.IsFutureTimelikeCurve β := by
    refine ⟨hβ_cont, B_per, ?_, ?_⟩
    · intro c d
      let N : Finset ℤ := Finset.Icc (⌊c / P⌋ - 1) (⌈d / P⌉ + 1)
      have hsub : B_per ∩ Icc c d ⊆
          ⋃ n ∈ (N : Set ℤ), (fun u ↦ u + (n : ℝ) * P) '' ((B ∩ Icc 0 P) ∪ {0, P}) := by
        rintro t ⟨htB, htc, htd⟩
        obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.mp htB
        have hu0 : 0 ≤ u := by
          rcases hu with ⟨_, h0, _⟩ | rfl | rfl <;> linarith
        have huP : u ≤ P := by
          rcases hu with ⟨_, _, h1⟩ | rfl | rfl <;> linarith
        refine mem_biUnion ?_ ⟨u, hu, rfl⟩
        simp only [N, Finset.mem_coe, Finset.mem_Icc]
        constructor
        · have h1 : c / P - 1 ≤ (n : ℝ) := by
            rw [sub_le_iff_le_add, div_le_iff₀ hP]; linarith
          have := Int.floor_le (c / P)
          exact_mod_cast (show ((⌊c / P⌋ - 1 : ℤ) : ℝ) ≤ (n : ℝ) by push_cast; linarith)
        · have h1 : (n : ℝ) ≤ d / P := by
            rw [le_div_iff₀ hP]; linarith
          have := Int.le_ceil (d / P)
          exact_mod_cast (show (n : ℝ) ≤ ((⌈d / P⌉ + 1 : ℤ) : ℝ) by push_cast; linarith)
      exact (N.finite_toSet.biUnion fun _ _ ↦
        (hBfin.union (Set.toFinite {0, P})).image _).subset hsub
    · intro c d hcd hdisj
      set n : ℤ := ⌊c / P⌋
      have hnc : (n : ℝ) * P ≤ c := by
        have := Int.floor_le (c / P); rwa [le_div_iff₀ hP] at this
      have hnd : d ≤ ((n + 1 : ℤ) : ℝ) * P := by
        by_contra hgt
        push Not at hgt
        have hlt : c < ((n + 1 : ℤ) : ℝ) * P := by
          have := Int.lt_floor_add_one (c / P); push_cast; rwa [div_lt_iff₀ hP] at this
        have hmem : ((n + 1 : ℤ) : ℝ) * P ∈ B_per :=
          mem_iUnion.mpr ⟨n + 1, 0, Or.inr (Or.inl rfl), by simp⟩
        exact Set.disjoint_left.mp hdisj ⟨hlt, hgt⟩ hmem
      have hEq : EqOn β (fun t ↦ α (t - (n : ℝ) * P)) (Icc c d) := fun t ht ↦
        hβ_on n t ⟨hnc.trans ht.1, ht.2.trans hnd⟩
      have hdisjB : Disjoint (Ioo (c - (n : ℝ) * P) (d - (n : ℝ) * P)) B :=
        Set.disjoint_left.mpr fun u hu huB ↦ by
          have hu_mem : u + (n : ℝ) * P ∈ B_per :=
            mem_iUnion.mpr ⟨n, u, Or.inl ⟨huB, by linarith [hu.1, hnc],
              by push_cast at hnd; linarith [hu.2, hnd]⟩, rfl⟩
          exact Set.disjoint_left.mp hdisj ⟨by linarith [hu.1], by linarith [hu.2]⟩ hu_mem
      obtain ⟨hsm, hfut⟩ := hαpiece (c - (n : ℝ) * P) (d - (n : ℝ) * P)
        (by linarith) (by linarith) (by push_cast at hnd; linarith) hdisjB
      have hmaps : MapsTo (fun t : ℝ ↦ t - (n : ℝ) * P) (Icc c d)
          (Icc (c - (n : ℝ) * P) (d - (n : ℝ) * P)) :=
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨(hsm.comp (contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const)).contMDiffOn
        hmaps).congr hEq, fun t ht ↦ ?_⟩
      have hmf : mfderivWithin 𝓘(ℝ, ℝ) I β (Icc c d) t =
          mfderivWithin 𝓘(ℝ, ℝ) I (fun r ↦ α (r - (n : ℝ) * P)) (Icc c d) t :=
        mfderivWithin_congr_of_mem hEq ht
      have hmd := hsm.mdifferentiableOn (by simp) (t - (n : ℝ) * P) (hmaps ht)
      have hshift : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ r - (n : ℝ) * P) (Icc c d) t
          (ContinuousLinearMap.id ℝ ℝ) := by
        have h1 := hasMFDerivAt_iff_hasFDerivAt.mpr
          ((hasDerivAt_id t).sub_const ((n : ℝ) * P)).hasFDerivAt
        refine h1.hasMFDerivWithinAt.congr_mfderiv ?_
        ext; simp
      have hcomp := hmd.hasMFDerivWithinAt.comp t hshift
        (show Icc c d ⊆ (fun r ↦ r - (n : ℝ) * P) ⁻¹' Icc (c - (n : ℝ) * P) (d - (n : ℝ) * P)
          from hmaps)
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc c d) t :=
        (uniqueDiffOn_Icc hcd t ht).uniqueMDiffWithinAt
      rw [hmf, hEq ht]
      change S.IsFutureTimelike ((α ∘ fun r ↦ r - (n : ℝ) * P) t)
        (mfderivWithin 𝓘(ℝ, ℝ) I (α ∘ fun r ↦ r - (n : ℝ) * P) (Icc c d) t (1 : ℝ))
      rw [hcomp.mfderivWithin hu]
      exact hfut (t - (n : ℝ) * P) (hmaps ht)
  have hβ_inext : IsInextendibleCurve β := by
    have hβ_n0 : ∀ k : ℕ, β ((k : ℝ) * P) = x := fun k ↦ by
      have h := hβ_on (k : ℤ) ((k : ℝ) * P) ⟨by simp, by push_cast; linarith⟩
      simpa [hα0] using h
    have hβ_nδ : ∀ k : ℕ, β ((k : ℝ) * P + δ) = α δ := fun k ↦ by
      have h := hβ_on (k : ℤ) ((k : ℝ) * P + δ)
        ⟨by push_cast; linarith [hδ.1], by push_cast; linarith [hδ.2]⟩
      simpa using h
    have hβ_neg0 : ∀ k : ℕ, β (-(k : ℝ) * P) = x := fun k ↦ by
      have h := hβ_on (-(k : ℤ)) (-(k : ℝ) * P) ⟨by simp, by push_cast; linarith⟩
      simpa [hα0] using h
    have hβ_negδ : ∀ k : ℕ, β (-(k : ℝ) * P + δ) = α δ := fun k ↦ by
      have h := hβ_on (-(k : ℤ)) (-(k : ℝ) * P + δ)
        ⟨by push_cast; linarith [hδ.1], by push_cast; linarith [hδ.2]⟩
      simpa using h
    constructor
    · rintro ⟨p, hp⟩
      have h1 : Tendsto (fun k : ℕ ↦ β ((k : ℝ) * P)) atTop (𝓝 p) :=
        hp.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hP)
      have h2 : Tendsto (fun k : ℕ ↦ β ((k : ℝ) * P + δ)) atTop (𝓝 p) :=
        hp.comp ((tendsto_natCast_atTop_atTop.atTop_mul_const hP).atTop_add tendsto_const_nhds)
      simp_rw [hβ_n0] at h1
      simp_rw [hβ_nδ] at h2
      have hpx : x = p := tendsto_nhds_unique tendsto_const_nhds h1
      have hpδ : α δ = p := tendsto_nhds_unique tendsto_const_nhds h2
      exact hαδ (hpδ.trans hpx.symm)
    · rintro ⟨p, hp⟩
      have hnegP : Tendsto (fun k : ℕ ↦ -(k : ℝ) * P) atTop atBot := by
        have heq : (fun k : ℕ ↦ -(k : ℝ) * P) = fun k : ℕ ↦ -((k : ℝ) * P) := by
          funext k; ring
        rw [heq]
        exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hP)
      have h1 : Tendsto (fun k : ℕ ↦ β (-(k : ℝ) * P)) atTop (𝓝 p) := hp.comp hnegP
      have h2 : Tendsto (fun k : ℕ ↦ β (-(k : ℝ) * P + δ)) atTop (𝓝 p) :=
        hp.comp (hnegP.atBot_add tendsto_const_nhds)
      simp_rw [hβ_neg0] at h1
      simp_rw [hβ_negδ] at h2
      have hpx : x = p := tendsto_nhds_unique tendsto_const_nhds h1
      have hpδ : α δ = p := tendsto_nhds_unique tendsto_const_nhds h2
      exact hαδ (hpδ.trans hpx.symm)
  obtain ⟨t₀, ht₀, huniq⟩ := hC β hβ_curve hβ_inext
  have ht₁ : β (t₀ + P) ∈ C := by rw [hβ_per]; exact ht₀
  have heq : t₀ + P = t₀ := huniq (t₀ + P) ht₁
  linarith

/-! ### Chart straight-line timelike lemma and openness of `I⁺` and `I⁻` -/

/-- Finite sums of continuous-at functions into `ℝ` are continuous at the point. -/
private lemma continuousAt_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a ↦ ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    have h1 : ContinuousAt (f i) x := hf i (Finset.mem_insert_self i s)
    have h2 : ContinuousAt (fun a ↦ ∑ j ∈ s, f j a) x :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr (Eventually.of_forall fun a ↦ by simp [Finset.sum_insert hi])

/-- **Openness of the future timelike cone in a chart.** At any `q : M` and any future-directed
timelike `v₀ ∈ T_q M`, there exist `r > 0` and `δ > 0` such that `ball (φ q) r ⊆ φ.target` (where
`φ = extChartAt I q`) and for every `z ∈ ball (φ q) r` and `w ∈ ball v₀ δ`, the coordinate vector
`w` transported to `φ.symm z` is future-directed timelike. -/
theorem exists_chart_futureTimelike_ball [I.Boundaryless] {q : M} {v₀ : TangentSpace I q}
    (hv₀ : S.IsFutureTimelike q v₀) :
    ∃ r > 0, ∃ δ > 0, Metric.ball (extChartAt I q q) r ⊆ (extChartAt I q).target ∧
      ∀ z ∈ Metric.ball (extChartAt I q q) r,
        ∀ w ∈ Metric.ball ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ q v₀) δ,
          S.IsFutureTimelike ((extChartAt I q).symm z)
            ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm z) w) := by
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  have hqbase : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  set w₀ : E := e.continuousLinearMapAt ℝ q v₀
  have hew₀ : e.symmL ℝ q w₀ = v₀ := by
    dsimp [w₀]
    rw [Trivialization.symmL_apply e hqbase, e.continuousLinearMapAt_apply_of_mem ℝ hqbase]
    exact e.symm_apply_apply_mk hqbase v₀
  let b := Module.finBasis ℝ E
  have hframe (i : Fin (Module.finrank ℝ E)) :
      CMDiffAt ∞ (T% (fun x : M ↦ e.symmL ℝ x (b i))) q := by
    rw [e.contMDiffAt_section_iff hqbase]
    refine (contMDiffAt_const (c := b i)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hqbase] with x hx
    simp [Trivialization.symmL_apply e hx, Trivialization.apply_mk_symm e hx]
  have hcont_gg : ContinuousAt (fun p : M × E ↦ S.g p.1 (e.symmL ℝ p.1 p.2) (e.symmL ℝ p.1 p.2))
      (q, w₀) := by
    have hEq : (fun p : M × E ↦ S.g p.1 (e.symmL ℝ p.1 p.2) (e.symmL ℝ p.1 p.2)) =
        fun p : M × E ↦ ∑ i, ∑ j, (b.repr p.2 i * b.repr p.2 j) *
          S.g p.1 (e.symmL ℝ p.1 (b i)) (e.symmL ℝ p.1 (b j)) := by
      funext ⟨x, w⟩
      have hw : w = ∑ i, b.repr w i • b i := (b.sum_repr w).symm
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [S.symm x (e.symmL ℝ x (b j)) (e.symmL ℝ x (b i))]
      ring
    rw [hEq]
    refine continuousAt_finset_sum_real _ fun i _ ↦ continuousAt_finset_sum_real _ fun j _ ↦ ?_
    have hc1 : Continuous (fun w : E ↦ b.repr w i) :=
      (LinearMap.toContinuousLinearMap (b.coord i)).continuous
    have hc2 : Continuous (fun w : E ↦ b.repr w j) :=
      (LinearMap.toContinuousLinearMap (b.coord j)).continuous
    have hg : ContinuousAt (fun x : M ↦ S.g x (e.symmL ℝ x (b i)) (e.symmL ℝ x (b j))) q :=
      (S.contMDiffAt_g_apply (hframe i) (hframe j)).continuousAt
    have hgf : ContinuousAt
        (fun p : M × E ↦ S.g p.1 (e.symmL ℝ p.1 (b i)) (e.symmL ℝ p.1 (b j))) (q, w₀) :=
      ContinuousAt.comp_of_eq hg continuousAt_fst rfl
    exact ((hc1.continuousAt.comp continuousAt_snd).mul
      (hc2.continuousAt.comp continuousAt_snd)).mul hgf
  have hcont_gT : ContinuousAt
      (fun p : M × E ↦ S.g p.1 (e.symmL ℝ p.1 p.2) (S.timeOrientation p.1)) (q, w₀) := by
    have hEq : (fun p : M × E ↦ S.g p.1 (e.symmL ℝ p.1 p.2) (S.timeOrientation p.1)) =
        fun p : M × E ↦ ∑ i, b.repr p.2 i *
          S.g p.1 (e.symmL ℝ p.1 (b i)) (S.timeOrientation p.1) := by
      funext ⟨x, w⟩
      have hw : w = ∑ i, b.repr w i • b i := (b.sum_repr w).symm
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    rw [hEq]
    refine continuousAt_finset_sum_real _ fun i _ ↦ ?_
    have hc1 : Continuous (fun w : E ↦ b.repr w i) :=
      (LinearMap.toContinuousLinearMap (b.coord i)).continuous
    have hg : ContinuousAt (fun x : M ↦ S.g x (e.symmL ℝ x (b i)) (S.timeOrientation x)) q :=
      (S.contMDiffAt_g_apply (hframe i) (S.timeOrientation_contMDiff q)).continuousAt
    have hgf : ContinuousAt
        (fun p : M × E ↦ S.g p.1 (e.symmL ℝ p.1 (b i)) (S.timeOrientation p.1)) (q, w₀) :=
      ContinuousAt.comp_of_eq hg continuousAt_fst rfl
    exact (hc1.continuousAt.comp continuousAt_snd).mul hgf
  have hsymm_cont : ContinuousAt φ.symm (φ q) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))).continuousAt
  have hcont_symm : ContinuousAt (fun p : E × E ↦ (φ.symm p.1, p.2)) (φ q, w₀) :=
    (ContinuousAt.comp_of_eq hsymm_cont continuousAt_fst rfl).prodMk continuousAt_snd
  have hφq : φ.symm (φ q) = q := extChartAt_to_inv q
  have h1 : ∀ᶠ p : E × E in 𝓝 (φ q, w₀),
      S.g (φ.symm p.1) (e.symmL ℝ (φ.symm p.1) p.2) (e.symmL ℝ (φ.symm p.1) p.2) < 0 := by
    have hnhds1 : {r : ℝ | r < 0} ∈
        𝓝 (S.g (φ.symm (φ q)) (e.symmL ℝ (φ.symm (φ q)) w₀) (e.symmL ℝ (φ.symm (φ q)) w₀)) := by
      rw [hφq, hew₀]; exact gt_mem_nhds hv₀.1
    exact (ContinuousAt.comp_of_eq hcont_gg hcont_symm (by simp [hφq])).eventually hnhds1
  have h2 : ∀ᶠ p : E × E in 𝓝 (φ q, w₀),
      S.g (φ.symm p.1) (e.symmL ℝ (φ.symm p.1) p.2) (S.timeOrientation (φ.symm p.1)) < 0 := by
    have hnhds2 : {r : ℝ | r < 0} ∈
        𝓝 (S.g (φ.symm (φ q)) (e.symmL ℝ (φ.symm (φ q)) w₀) (S.timeOrientation (φ.symm (φ q)))) :=
          by
      rw [hφq, hew₀]; exact gt_mem_nhds hv₀.2
    exact (ContinuousAt.comp_of_eq hcont_gT hcont_symm (by simp [hφq])).eventually hnhds2
  have h3 : ∀ᶠ p : E × E in 𝓝 (φ q, w₀), p.1 ∈ φ.target :=
    (continuousAt_fst : ContinuousAt Prod.fst (φ q, w₀)).eventually (extChartAt_target_mem_nhds q)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (h3.and (h1.and h2))
  refine ⟨ρ, hρ, ρ, hρ, fun z hz ↦ (hball (show (z, w₀) ∈ Metric.ball (φ q, w₀) ρ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hz, by simpa using hρ⟩)).1, fun z hz w hw ↦ ?_⟩
  have hmem : (z, w) ∈ Metric.ball (φ q, w₀) ρ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hz, hw⟩
  exact (hball hmem).2

/-- A straight line segment in a chart whose constant velocity lies in the future timelike cone at
every point of the segment is a smooth future-directed timelike curve on `[a, b]`. -/
theorem isFutureTimelikeCurveOn_chartSegment [I.Boundaryless] {q : M} {r : ℝ}
    (hr : Metric.ball (extChartAt I q q) r ⊆ (extChartAt I q).target)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ Metric.ball (extChartAt I q q) r)
    (hz₂ : z₂ ∈ Metric.ball (extChartAt I q q) r) {a b : ℝ} (hab : a < b)
    (hfut : ∀ z ∈ Metric.ball (extChartAt I q q) r,
      S.IsFutureTimelike ((extChartAt I q).symm z)
        ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm z)
          ((b - a)⁻¹ • (z₂ - z₁)))) :
    let σ : ℝ → M := fun t ↦ (extChartAt I q).symm (z₁ + ((t - a) / (b - a)) • (z₂ - z₁))
    σ a = (extChartAt I q).symm z₁ ∧ σ b = (extChartAt I q).symm z₂ ∧
      S.IsFutureTimelikeCurveOn σ a b := by
  set φ := extChartAt I q
  set ℓ : ℝ → E := fun t ↦ z₁ + ((t - a) / (b - a)) • (z₂ - z₁)
  set σ : ℝ → M := fun t ↦ φ.symm (ℓ t)
  have hℓ_ball : ∀ t ∈ Icc a b, ℓ t ∈ Metric.ball (φ q) r := by
    intro t ht
    have hs0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le
    have hs1 : (t - a) / (b - a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith [ht.2])
    have hconv : ℓ t = (1 - (t - a) / (b - a)) • z₁ + ((t - a) / (b - a)) • z₂ := by
      simp only [ℓ, sub_smul, one_smul, smul_sub]; abel
    rw [hconv]
    exact (convex_ball (φ q) r) hz₁ hz₂ (sub_nonneg.mpr hs1) hs0 (by ring)
  have hℓ_sm : ContDiff ℝ ∞ ℓ :=
    contDiff_const.add (((contDiff_id.sub contDiff_const).div_const (b - a)).smul contDiff_const)
  have hσ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ σ (Icc a b) :=
    (contMDiffOn_extChartAt_symm q).comp hℓ_sm.contMDiff.contMDiffOn
      fun t ht ↦ hr (hℓ_ball t ht)
  have hℓ_deriv : ∀ t : ℝ, HasDerivAt ℓ ((b - a)⁻¹ • (z₂ - z₁)) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (r - a) / (b - a)) ((b - a)⁻¹) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const a).div_const (b - a)
    simpa [ℓ] using (h1.smul_const (z₂ - z₁)).const_add z₁
  have hσ_a : σ a = φ.symm z₁ := by simp [σ, ℓ]
  have hσ_b : σ b = φ.symm z₂ := by
    simp [σ, ℓ, div_self (sub_pos.mpr hab).ne']
  refine ⟨hσ_a, hσ_b, hab, hσ_sm.continuousOn, ∅, by simp, fun c d hc hcd hd _ ↦
    ⟨hσ_sm.mono (Icc_subset_Icc hc hd), fun t ht ↦ ?_⟩⟩
  have htb : t ∈ Icc a b := ⟨hc.trans ht.1, ht.2.trans hd⟩
  have hmem_t : ℓ t ∈ φ.target := hr (hℓ_ball t htb)
  have hφ_symm_deriv := hasMFDerivAt_extChartAt_symm_eq_symmL (I := I) hmem_t
  have hcomp := hφ_symm_deriv.comp t (hasMFDerivAt_iff_hasFDerivAt.mpr (hℓ_deriv t).hasFDerivAt)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc c d) t :=
    (uniqueDiffOn_Icc hcd t ht).uniqueMDiffWithinAt
  change S.IsFutureTimelike ((φ.symm ∘ ℓ) t)
    (mfderivWithin 𝓘(ℝ, ℝ) I (φ.symm ∘ ℓ) (Icc c d) t (1 : ℝ))
  rw [hcomp.hasMFDerivWithinAt.mfderivWithin hu]
  have heval : (((trivializationAt E (TangentSpace I) q).symmL ℝ (φ.symm (ℓ t))).comp
      (toSpanSingleton ℝ ((b - a)⁻¹ • (z₂ - z₁)))) (1 : ℝ) =
      (trivializationAt E (TangentSpace I) q).symmL ℝ (φ.symm (ℓ t)) ((b - a)⁻¹ • (z₂ - z₁)) := by
    simp
  exact heval.symm ▸ hfut (ℓ t) (hℓ_ball t htb)

/-- **Openness of the chronological future `I⁺(A)`.** -/
theorem isOpen_chronologicalFuture [I.Boundaryless] (A : Set M) :
    IsOpen (S.chronologicalFuture A) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hxA, γ, a, b, hγa, hγb, hab, hγcont, B, hBfin, hγpiece⟩
  have hBb : ((B ∩ Icc a b) \ {b}).Finite := hBfin.sdiff
  have hb_not : b ∉ (B ∩ Icc a b) \ {b} := fun h ↦ h.2 rfl
  obtain ⟨ε₁, hε₁, hballB⟩ := Metric.mem_nhds_iff.mp (hBb.isClosed.isOpen_compl.mem_nhds hb_not)
  set a' : ℝ := max a (b - ε₁ / 2)
  have ha'b : a' < b := max_lt hab (by linarith)
  have haa' : a ≤ a' := le_max_left _ _
  have hdisj : Disjoint (Ioo a' b) B := Set.disjoint_left.mpr fun u hu huB ↦ by
    have hu1 : u ∈ (B ∩ Icc a b) \ {b} := ⟨⟨huB, haa'.trans hu.1.le, hu.2.le⟩, hu.2.ne⟩
    have hu2 : u ∈ Metric.ball b ε₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hu.2)]
      linarith [le_max_right a (b - ε₁ / 2), hu.1]
    exact hballB hu2 hu1
  obtain ⟨hsm, hfut⟩ := hγpiece a' b haa' ha'b le_rfl hdisj
  set v₀ : TangentSpace I y := hγb ▸ mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a' b) b (1 : ℝ)
  have hv₀ : S.IsFutureTimelike y v₀ := by
    subst hγb; exact hfut b ⟨ha'b.le, le_rfl⟩
  obtain ⟨r, hr, δ, hδ, hr_sub, hcone⟩ := S.exists_chart_futureTimelike_ball hv₀
  set φ := extChartAt I y
  set e := trivializationAt E (TangentSpace I) y
  set w₀ : E := e.continuousLinearMapAt ℝ y v₀
  have hφγ_deriv : HasDerivWithinAt (φ ∘ γ) w₀ (Icc a' b) b := by
    have hγd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Icc a' b) b
        (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a' b) b) :=
      (hsm.mdifferentiableOn (by simp) b ⟨ha'b.le, le_rfl⟩).hasMFDerivWithinAt
    have hsrc : γ b ∈ (chartAt H y).source := by rw [hγb]; exact mem_chart_source H y
    have hφd := hasMFDerivAt_extChartAt_eq_triv (I := I) hsrc
    have hfd : HasFDerivWithinAt (φ ∘ γ)
        (e.continuousLinearMapAt ℝ (γ b) ∘L mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a' b) b) (Icc a' b) b :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp (hφd.comp_hasMFDerivWithinAt b hγd)
    have hw : (e.continuousLinearMapAt ℝ (γ b) ∘L mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a' b) b) (1 : ℝ) =
        w₀ := by
      subst hγb; rfl
    rw [← hw]
    exact hfd.hasDerivWithinAt
  have hslope' : Tendsto (fun t ↦ (b - t)⁻¹ • (φ y - φ (γ t))) (𝓝[Ioo a' b] b) (𝓝 w₀) := by
    have hsub : Ioo a' b ⊆ Icc a' b \ {b} := fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.2.ne⟩
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hφγ_deriv).mono_left (nhdsWithin_mono b hsub)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [slope_def_module, Function.comp_apply, hγb]
    rw [← neg_sub b t, inv_neg, neg_smul, ← smul_neg, neg_sub]
  have hγ_src : ∀ᶠ t in 𝓝[Ioo a' b] b, γ t ∈ φ.source :=
    ((hγcont b ⟨hab.le, le_rfl⟩).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc haa' le_rfl))).eventually
      (by rw [hγb]; exact extChartAt_source_mem_nhds y)
  have hγ_near : ∀ᶠ t in 𝓝[Ioo a' b] b, φ (γ t) ∈ Metric.ball (φ y) r := by
    have hcont_b : ContinuousWithinAt (φ ∘ γ) (Icc a' b) b := by
      have h1 : ContinuousAt φ (γ b) := by rw [hγb]; exact continuousAt_extChartAt (I := I) y
      exact h1.comp_continuousWithinAt
        ((hγcont b ⟨hab.le, le_rfl⟩).mono (Icc_subset_Icc haa' le_rfl))
    have hball_mem : Metric.ball (φ y) r ∈ 𝓝 ((φ ∘ γ) b) := by
      rw [Function.comp_apply, hγb]; exact Metric.ball_mem_nhds (φ y) hr
    exact (hcont_b.mono Ioo_subset_Icc_self).eventually hball_mem
  have h_ev : ∀ᶠ t in 𝓝[Ioo a' b] b,
      γ t ∈ φ.source ∧ φ (γ t) ∈ Metric.ball (φ y) r ∧
        (b - t)⁻¹ • (φ y - φ (γ t)) ∈ Metric.ball w₀ (δ / 2) :=
    hγ_src.and (hγ_near.and (hslope'.eventually (Metric.ball_mem_nhds w₀ (half_pos hδ))))
  have : (𝓝[Ioo a' b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo ha'b.ne]; exact ⟨ha'b.le, le_rfl⟩)
  obtain ⟨t₁, ⟨hγt₁_src, ht₁_ball, ht₁_slope⟩, ht₁_Ioo⟩ := (h_ev.and self_mem_nhdsWithin).exists
  have hbt₁ : 0 < b - t₁ := sub_pos.mpr ht₁_Ioo.2
  set ρ' : ℝ := min r ((b - t₁) * (δ / 2))
  have hρ' : 0 < ρ' := lt_min hr (mul_pos hbt₁ (half_pos hδ))
  have hW : φ.source ∩ φ ⁻¹' Metric.ball (φ y) ρ' ∈ 𝓝 y :=
    inter_mem (extChartAt_source_mem_nhds y)
      ((continuousAt_extChartAt (I := I) y).preimage_mem_nhds (Metric.ball_mem_nhds (φ y) hρ'))
  refine mem_of_superset hW fun y' ⟨hy'src, hy'ball⟩ ↦ ?_
  rw [mem_preimage] at hy'ball
  have hy'_r : φ y' ∈ Metric.ball (φ y) r :=
    Metric.ball_subset_ball (min_le_left _ _) hy'ball
  have hslope_y' : (b - t₁)⁻¹ • (φ y' - φ (γ t₁)) ∈ Metric.ball w₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm] at ht₁_slope hy'ball ⊢
    have hsplit : (b - t₁)⁻¹ • (φ y' - φ (γ t₁)) - w₀ =
        ((b - t₁)⁻¹ • (φ y - φ (γ t₁)) - w₀) + (b - t₁)⁻¹ • (φ y' - φ y) := by
      rw [sub_add_eq_add_sub, ← smul_add]; congr 1; abel
    rw [hsplit]
    calc ‖((b - t₁)⁻¹ • (φ y - φ (γ t₁)) - w₀) + (b - t₁)⁻¹ • (φ y' - φ y)‖
        ≤ ‖(b - t₁)⁻¹ • (φ y - φ (γ t₁)) - w₀‖ + ‖(b - t₁)⁻¹ • (φ y' - φ y)‖ := norm_add_le _ _
      _ < δ / 2 + (b - t₁)⁻¹ * ((b - t₁) * (δ / 2)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbt₁)]
          have hy'2 : ‖φ y' - φ y‖ < (b - t₁) * (δ / 2) :=
            lt_of_lt_of_le hy'ball (min_le_right _ _)
          gcongr
      _ = δ := by field_simp [hbt₁.ne']; ring
  obtain ⟨hσa, hσb, hσ⟩ := S.isFutureTimelikeCurveOn_chartSegment hr_sub ht₁_ball hy'_r ht₁_Ioo.2
    (fun z hz ↦ hcone z hz _ hslope_y')
  dsimp only at hσa hσb
  have hprec1 : S.ChronologicallyPrecedes x (γ t₁) :=
    ⟨γ, a, t₁, hγa, rfl,
      (show S.IsFutureTimelikeCurveOn γ a b from ⟨hab, hγcont, B, hBfin, hγpiece⟩).mono
        le_rfl (haa'.trans_lt ht₁_Ioo.1) ht₁_Ioo.2.le⟩
  have hprec2 : S.ChronologicallyPrecedes (γ t₁) y' :=
    ⟨_, t₁, b, by rw [hσa, φ.left_inv hγt₁_src], by rw [hσb, φ.left_inv hy'src], hσ⟩
  exact ⟨x, hxA, hprec1.trans hprec2⟩

/-- **Openness of the chronological past `I⁻(A)`.** -/
theorem isOpen_chronologicalPast [I.Boundaryless] (A : Set M) :
    IsOpen (S.chronologicalPast A) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y, hyA, γ, a, b, hγa, hγb, hab, hγcont, B, hBfin, hγpiece⟩
  have hBa : ((B ∩ Icc a b) \ {a}).Finite := hBfin.sdiff
  have ha_not : a ∉ (B ∩ Icc a b) \ {a} := fun h ↦ h.2 rfl
  obtain ⟨ε₁, hε₁, hballB⟩ := Metric.mem_nhds_iff.mp (hBa.isClosed.isOpen_compl.mem_nhds ha_not)
  set b' : ℝ := min b (a + ε₁ / 2)
  have hab' : a < b' := lt_min hab (by linarith)
  have hb'b : b' ≤ b := min_le_left _ _
  have hdisj : Disjoint (Ioo a b') B := Set.disjoint_left.mpr fun u hu huB ↦ by
    have hu1 : u ∈ (B ∩ Icc a b) \ {a} := ⟨⟨huB, hu.1.le, hu.2.le.trans hb'b⟩, hu.1.ne'⟩
    have hu2 : u ∈ Metric.ball a ε₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
      linarith [min_le_right b (a + ε₁ / 2), hu.2]
    exact hballB hu2 hu1
  obtain ⟨hsm, hfut⟩ := hγpiece a b' le_rfl hab' hb'b hdisj
  set v₀ : TangentSpace I x := hγa ▸ mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b') a (1 : ℝ)
  have hv₀ : S.IsFutureTimelike x v₀ := by
    subst hγa; exact hfut a ⟨le_rfl, hab'.le⟩
  obtain ⟨r, hr, δ, hδ, hr_sub, hcone⟩ := S.exists_chart_futureTimelike_ball hv₀
  set φ := extChartAt I x
  set e := trivializationAt E (TangentSpace I) x
  set w₀ : E := e.continuousLinearMapAt ℝ x v₀
  have hφγ_deriv : HasDerivWithinAt (φ ∘ γ) w₀ (Icc a b') a := by
    have hγd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Icc a b') a
        (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b') a) :=
      (hsm.mdifferentiableOn (by simp) a ⟨le_rfl, hab'.le⟩).hasMFDerivWithinAt
    have hsrc : γ a ∈ (chartAt H x).source := by rw [hγa]; exact mem_chart_source H x
    have hφd := hasMFDerivAt_extChartAt_eq_triv (I := I) hsrc
    have hfd : HasFDerivWithinAt (φ ∘ γ)
        (e.continuousLinearMapAt ℝ (γ a) ∘L mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b') a) (Icc a b') a :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp (hφd.comp_hasMFDerivWithinAt a hγd)
    have hw : (e.continuousLinearMapAt ℝ (γ a) ∘L mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b') a) (1 : ℝ) =
        w₀ := by
      subst hγa; rfl
    rw [← hw]
    exact hfd.hasDerivWithinAt
  have hslope' : Tendsto (fun t ↦ (t - a)⁻¹ • (φ (γ t) - φ x)) (𝓝[Ioo a b'] a) (𝓝 w₀) := by
    have hsub : Ioo a b' ⊆ Icc a b' \ {a} := fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hφγ_deriv).mono_left (nhdsWithin_mono a hsub)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_module, Function.comp_apply, hγa]
  have hγ_src : ∀ᶠ t in 𝓝[Ioo a b'] a, γ t ∈ φ.source :=
    ((hγcont a ⟨le_rfl, hab.le⟩).mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hb'b))).eventually
      (by rw [hγa]; exact extChartAt_source_mem_nhds x)
  have hγ_near : ∀ᶠ t in 𝓝[Ioo a b'] a, φ (γ t) ∈ Metric.ball (φ x) r := by
    have hcont_a : ContinuousWithinAt (φ ∘ γ) (Icc a b') a := by
      have h1 : ContinuousAt φ (γ a) := by rw [hγa]; exact continuousAt_extChartAt (I := I) x
      exact h1.comp_continuousWithinAt
        ((hγcont a ⟨le_rfl, hab.le⟩).mono (Icc_subset_Icc le_rfl hb'b))
    have hball_mem : Metric.ball (φ x) r ∈ 𝓝 ((φ ∘ γ) a) := by
      rw [Function.comp_apply, hγa]; exact Metric.ball_mem_nhds (φ x) hr
    exact (hcont_a.mono Ioo_subset_Icc_self).eventually hball_mem
  have h_ev : ∀ᶠ t in 𝓝[Ioo a b'] a,
      γ t ∈ φ.source ∧ φ (γ t) ∈ Metric.ball (φ x) r ∧
        (t - a)⁻¹ • (φ (γ t) - φ x) ∈ Metric.ball w₀ (δ / 2) :=
    hγ_src.and (hγ_near.and (hslope'.eventually (Metric.ball_mem_nhds w₀ (half_pos hδ))))
  have : (𝓝[Ioo a b'] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo hab'.ne]; exact ⟨le_rfl, hab'.le⟩)
  obtain ⟨t₁, ⟨hγt₁_src, ht₁_ball, ht₁_slope⟩, ht₁_Ioo⟩ := (h_ev.and self_mem_nhdsWithin).exists
  have ht₁a : 0 < t₁ - a := sub_pos.mpr ht₁_Ioo.1
  set ρ' : ℝ := min r ((t₁ - a) * (δ / 2))
  have hρ' : 0 < ρ' := lt_min hr (mul_pos ht₁a (half_pos hδ))
  have hW : φ.source ∩ φ ⁻¹' Metric.ball (φ x) ρ' ∈ 𝓝 x :=
    inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt (I := I) x).preimage_mem_nhds (Metric.ball_mem_nhds (φ x) hρ'))
  refine mem_of_superset hW fun x' ⟨hx'src, hx'ball⟩ ↦ ?_
  rw [mem_preimage] at hx'ball
  have hx'_r : φ x' ∈ Metric.ball (φ x) r := Metric.ball_subset_ball (min_le_left _ _) hx'ball
  have hslope_x' : (t₁ - a)⁻¹ • (φ (γ t₁) - φ x') ∈ Metric.ball w₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm] at ht₁_slope hx'ball ⊢
    have hsplit : (t₁ - a)⁻¹ • (φ (γ t₁) - φ x') - w₀ =
        ((t₁ - a)⁻¹ • (φ (γ t₁) - φ x) - w₀) + (t₁ - a)⁻¹ • (φ x - φ x') := by
      rw [sub_add_eq_add_sub, ← smul_add]; congr 1; abel
    rw [hsplit]
    calc ‖((t₁ - a)⁻¹ • (φ (γ t₁) - φ x) - w₀) + (t₁ - a)⁻¹ • (φ x - φ x')‖
        ≤ ‖(t₁ - a)⁻¹ • (φ (γ t₁) - φ x) - w₀‖ + ‖(t₁ - a)⁻¹ • (φ x - φ x')‖ := norm_add_le _ _
      _ < δ / 2 + (t₁ - a)⁻¹ * ((t₁ - a) * (δ / 2)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht₁a), norm_sub_rev (φ x) (φ x')]
          have hx'2 : ‖φ x' - φ x‖ < (t₁ - a) * (δ / 2) :=
            lt_of_lt_of_le hx'ball (min_le_right _ _)
          gcongr
      _ = δ := by field_simp [ht₁a.ne']; ring
  obtain ⟨hσa, hσb, hσ⟩ := S.isFutureTimelikeCurveOn_chartSegment hr_sub hx'_r ht₁_ball ht₁_Ioo.1
    (fun z hz ↦ hcone z hz _ hslope_x')
  dsimp only at hσa hσb
  have hprec1 : S.ChronologicallyPrecedes x' (γ t₁) :=
    ⟨_, a, t₁, by rw [hσa, φ.left_inv hx'src], by rw [hσb, φ.left_inv hγt₁_src], hσ⟩
  have hprec2 : S.ChronologicallyPrecedes (γ t₁) y :=
    ⟨γ, t₁, b, rfl, hγb,
      (show S.IsFutureTimelikeCurveOn γ a b from ⟨hab, hγcont, B, hBfin, hγpiece⟩).mono
        ht₁_Ioo.1.le (ht₁_Ioo.2.trans_le hb'b) le_rfl⟩
  exact ⟨y, hyA, hprec1.trans hprec2⟩

/-! ### Cauchy splitting `C × ℝ ≃ₜ M` and noncompactness of `∂ I⁺(K)` -/

/-- For a complete timelike vector field `V = completeTimelikeField S f` and a Cauchy hypersurface
`C`, every point `p : M` has a unique flow time `t : ℝ` such that `maximalMFlow V (t, p) ∈ C`.
We define `cauchyTime` as `-t`, so `maximalMFlow V (cauchyTime p, c) = p` for the unique
`c ∈ C` on the integral curve through `p`. -/
def cauchyTime [T2Space M] [I.Boundaryless] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c)) {C : Set M} (hC : S.IsCauchyHypersurface C)
    (p : M) : ℝ :=
  -(hC (maximalMIntegralCurve (S.completeTimelikeField f) p)
      (S.isFutureTimelikeCurve_completeTimelikeField hf hexh p)
      (S.isInextendibleCurve_completeTimelikeField hf hexh p)).choose

/-- Projection of `p : M` onto the Cauchy hypersurface `C` along the complete timelike flow. -/
def cauchyProj [T2Space M] [I.Boundaryless] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c)) {C : Set M} (hC : S.IsCauchyHypersurface C)
    (p : M) : C :=
  ⟨maximalMFlow (S.completeTimelikeField f) (-S.cauchyTime hf hexh hC p, p), by
    simpa [cauchyTime, neg_neg, maximalMFlow_apply] using
      (hC (maximalMIntegralCurve (S.completeTimelikeField f) p)
        (S.isFutureTimelikeCurve_completeTimelikeField hf hexh p)
        (S.isInextendibleCurve_completeTimelikeField hf hexh p)).choose_spec.1⟩

theorem cauchyTime_unique [T2Space M] [I.Boundaryless] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c)) {C : Set M} (hC : S.IsCauchyHypersurface C)
    {p : M} {t : ℝ} (ht : maximalMFlow (S.completeTimelikeField f) (t, p) ∈ C) :
    t = -S.cauchyTime hf hexh hC p := by
  simpa [cauchyTime, neg_neg] using
    (hC (maximalMIntegralCurve (S.completeTimelikeField f) p)
      (S.isFutureTimelikeCurve_completeTimelikeField hf hexh p)
      (S.isInextendibleCurve_completeTimelikeField hf hexh p)).choose_spec.2 t ht

theorem maximalMFlow_cauchyTime_cauchyProj [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {C : Set M} (hC : S.IsCauchyHypersurface C) (p : M) :
    maximalMFlow (S.completeTimelikeField f)
      (S.cauchyTime hf hexh hC p, (S.cauchyProj hf hexh hC p : M)) = p := by
  set V := S.completeTimelikeField f
  have hV : CMDiff 1 (T% V) := (S.contMDiff_completeTimelikeField hf).of_le (by simp)
  have hdom : ∀ s : ℝ, (s, p) ∈ maximalMFlowDomain V := fun s ↦ by
    rw [mem_maximalMFlowDomain,
      S.maximalMIntegralCurveDomain_completeTimelikeField_eq_univ hf hexh p]
    exact mem_univ s
  have hadd := maximalMFlow_add hV (hdom (-S.cauchyTime hf hexh hC p))
    (hdom (S.cauchyTime hf hexh hC p + -S.cauchyTime hf hexh hC p))
  simpa [cauchyProj, maximalMFlow_zero] using hadd

theorem cauchyTime_maximalMFlow [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {C : Set M} (hC : S.IsCauchyHypersurface C) (t : ℝ) (c : C) :
    S.cauchyTime hf hexh hC (maximalMFlow (S.completeTimelikeField f) (t, (c : M))) = t := by
  set V := S.completeTimelikeField f
  have hV : CMDiff 1 (T% V) := (S.contMDiff_completeTimelikeField hf).of_le (by simp)
  have hdom : ∀ s x, (s, x) ∈ maximalMFlowDomain V := fun s x ↦ by
    rw [mem_maximalMFlowDomain,
      S.maximalMIntegralCurveDomain_completeTimelikeField_eq_univ hf hexh x]
    exact mem_univ s
  have hhit : maximalMFlow V (-t, maximalMFlow V (t, (c : M))) ∈ C := by
    rw [maximalMFlow_add hV (hdom t c) (hdom (-t + t) c)]
    simp
  have h := S.cauchyTime_unique hf hexh hC hhit
  linarith

theorem cauchyProj_maximalMFlow [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {C : Set M} (hC : S.IsCauchyHypersurface C) (t : ℝ) (c : C) :
    S.cauchyProj hf hexh hC (maximalMFlow (S.completeTimelikeField f) (t, (c : M))) = c := by
  set V := S.completeTimelikeField f
  have hV : CMDiff 1 (T% V) := (S.contMDiff_completeTimelikeField hf).of_le (by simp)
  have hdom : ∀ s x, (s, x) ∈ maximalMFlowDomain V := fun s x ↦ by
    rw [mem_maximalMFlowDomain,
      S.maximalMIntegralCurveDomain_completeTimelikeField_eq_univ hf hexh x]
    exact mem_univ s
  apply Subtype.ext
  change maximalMFlow V (-S.cauchyTime hf hexh hC (maximalMFlow V (t, (c : M))),
    maximalMFlow V (t, (c : M))) = c
  rw [S.cauchyTime_maximalMFlow hf hexh hC t c, maximalMFlow_add hV (hdom t c) (hdom (-t + t) c)]
  simp

/-- **Continuity of the Cauchy crossing time `cauchyTime`.** For `q = π_C(p) ∈ C`, splicing the
flow through nearby points `x` with the flow through `p` via short timelike chart segments near
`q` traps the crossing time of `x` in an arbitrarily small interval around that of `p`. -/
theorem continuous_cauchyTime [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {C : Set M} (hC : S.IsCauchyHypersurface C) :
    Continuous (S.cauchyTime hf hexh hC) := by
  set V := S.completeTimelikeField f
  have hV1 : CMDiff 1 (T% V) := (S.contMDiff_completeTimelikeField hf).of_le (by simp)
  have hdom : ∀ s x, (s, x) ∈ maximalMFlowDomain V := fun s x ↦ by
    rw [mem_maximalMFlowDomain,
      S.maximalMIntegralCurveDomain_completeTimelikeField_eq_univ hf hexh x]
    exact mem_univ s
  have hflow_cont : Continuous (maximalMFlow V) :=
    continuousOn_univ.mp ((continuousOn_maximalMFlow hV1).mono fun q _ ↦ hdom q.1 q.2)
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  set t₀ : ℝ := -S.cauchyTime hf hexh hC p
  set q : M := maximalMFlow V (t₀, p)
  have hqC : q ∈ C := (S.cauchyProj hf hexh hC p).2
  set γp : ℝ → M := maximalMIntegralCurve V p
  have hγp : IsMIntegralCurve γp V := S.isMIntegralCurve_completeTimelikeField hf hexh p
  have hγp_t₀ : γp t₀ = q := rfl
  obtain ⟨r, hr, δ, hδ, hr_sub, hcone⟩ :=
    S.exists_chart_futureTimelike_ball (S.isFutureTimelike_completeTimelikeField f q)
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  set w₀ : E := e.continuousLinearMapAt ℝ q (V q)
  have hderiv_p : HasDerivAt (φ ∘ γp) w₀ t₀ :=
    hasDerivAt_extChartAt_comp_of_isMIntegralCurveAt (hγp t₀)
      (show γp t₀ ∈ (chartAt H q).source from mem_chart_source H q)
  have hslope_p : Tendsto (fun t ↦ (t - t₀)⁻¹ • (φ (γp t) - φ q)) (𝓝[≠] t₀) (𝓝 w₀) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv_p
    refine h1.congr fun t ↦ ?_
    simp [slope_def_module, Function.comp_apply, hγp_t₀]
  have hcont_p : ContinuousAt γp t₀ := (hγp t₀).continuousAt
  have hsub_tend : Tendsto (fun η : ℝ ↦ t₀ - η) (𝓝 0) (𝓝 t₀) := by
    simpa [sub_zero] using
      (tendsto_const_nhds (x := t₀)).sub (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  have hadd_tend : Tendsto (fun η : ℝ ↦ t₀ + η) (𝓝 0) (𝓝 t₀) := by
    simpa [add_zero] using
      (tendsto_const_nhds (x := t₀)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  have h_pos_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      η < ε ∧
      γp (t₀ - η) ∈ φ.source ∧ φ (γp (t₀ - η)) ∈ Metric.ball (φ q) r ∧
      η⁻¹ • (φ q - φ (γp (t₀ - η))) ∈ Metric.ball w₀ (δ / 2) ∧
      γp (t₀ + η) ∈ φ.source ∧ φ (γp (t₀ + η)) ∈ Metric.ball (φ q) r ∧
      η⁻¹ • (φ (γp (t₀ + η)) - φ q) ∈ Metric.ball w₀ (δ / 2) := by
    have ht_lt : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < ε := nhdsWithin_le_nhds (Iio_mem_nhds hε)
    have ht_sub_nhds : Tendsto (fun η : ℝ ↦ t₀ - η) (𝓝[>] 0) (𝓝[≠] t₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hsub_tend.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hpos : 0 < η := hη
      change t₀ - η ≠ t₀
      linarith
    have ht_add_nhds : Tendsto (fun η : ℝ ↦ t₀ + η) (𝓝[>] 0) (𝓝[≠] t₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hadd_tend.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hpos : 0 < η := hη
      change t₀ + η ≠ t₀
      linarith
    have hsub_src : ∀ᶠ η in 𝓝[>] (0 : ℝ), γp (t₀ - η) ∈ φ.source :=
      (hcont_p.tendsto.comp hsub_tend).eventually (extChartAt_source_mem_nhds q)
        |>.filter_mono nhdsWithin_le_nhds
    have hadd_src : ∀ᶠ η in 𝓝[>] (0 : ℝ), γp (t₀ + η) ∈ φ.source :=
      (hcont_p.tendsto.comp hadd_tend).eventually (extChartAt_source_mem_nhds q)
        |>.filter_mono nhdsWithin_le_nhds
    have hφγ_cont : ContinuousAt (φ ∘ γp) t₀ :=
      (continuousAt_extChartAt (I := I) q).comp hcont_p
    have hball_q : Metric.ball (φ q) r ∈ 𝓝 ((φ ∘ γp) t₀) := by
      rw [Function.comp_apply, hγp_t₀]; exact Metric.ball_mem_nhds (φ q) hr
    have hsub_ball : ∀ᶠ η in 𝓝[>] (0 : ℝ), φ (γp (t₀ - η)) ∈ Metric.ball (φ q) r :=
      (hφγ_cont.tendsto.comp hsub_tend).eventually hball_q |>.filter_mono nhdsWithin_le_nhds
    have hadd_ball : ∀ᶠ η in 𝓝[>] (0 : ℝ), φ (γp (t₀ + η)) ∈ Metric.ball (φ q) r :=
      (hφγ_cont.tendsto.comp hadd_tend).eventually hball_q |>.filter_mono nhdsWithin_le_nhds
    have hsub_slope : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        η⁻¹ • (φ q - φ (γp (t₀ - η))) ∈ Metric.ball w₀ (δ / 2) := by
      have h1 := (hslope_p.comp ht_sub_nhds).eventually (Metric.ball_mem_nhds w₀ (half_pos hδ))
      filter_upwards [h1] with η hη
      have heq : (t₀ - η - t₀)⁻¹ • (φ (γp (t₀ - η)) - φ q) = η⁻¹ • (φ q - φ (γp (t₀ - η))) := by
        rw [sub_sub_cancel_left, inv_neg, neg_smul, ← smul_neg, neg_sub]
      rwa [← heq]
    have hadd_slope : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        η⁻¹ • (φ (γp (t₀ + η)) - φ q) ∈ Metric.ball w₀ (δ / 2) := by
      have h1 := (hslope_p.comp ht_add_nhds).eventually (Metric.ball_mem_nhds w₀ (half_pos hδ))
      filter_upwards [h1] with η hη
      simpa using hη
    filter_upwards [ht_lt, hsub_src, hsub_ball, hsub_slope, hadd_src, hadd_ball, hadd_slope]
      with η h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨η, ⟨hη_lt, hL_src, hL_ball, hL_slope, hR_src, hR_ball, hR_slope⟩, hη_pos⟩ :=
    (h_pos_ev.and self_mem_nhdsWithin).exists
  have hU_ev : ∀ᶠ x in 𝓝 p,
      maximalMFlow V (t₀ - η, x) ∈ φ.source ∧
      φ (maximalMFlow V (t₀ - η, x)) ∈ Metric.ball (φ q) r ∧
      η⁻¹ • (φ q - φ (maximalMFlow V (t₀ - η, x))) ∈ Metric.ball w₀ δ ∧
      maximalMFlow V (t₀ + η, x) ∈ φ.source ∧
      φ (maximalMFlow V (t₀ + η, x)) ∈ Metric.ball (φ q) r ∧
      η⁻¹ • (φ (maximalMFlow V (t₀ + η, x)) - φ q) ∈ Metric.ball w₀ δ := by
    have hfL : ContinuousAt (fun x ↦ maximalMFlow V (t₀ - η, x)) p :=
      hflow_cont.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hfR : ContinuousAt (fun x ↦ maximalMFlow V (t₀ + η, x)) p :=
      hflow_cont.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hφL : ContinuousAt (fun x ↦ φ (maximalMFlow V (t₀ - η, x))) p :=
      (continuousAt_extChartAt' (I := I) (by simpa [φ, extChartAt_source] using hL_src)).comp hfL
    have hφR : ContinuousAt (fun x ↦ φ (maximalMFlow V (t₀ + η, x))) p :=
      (continuousAt_extChartAt' (I := I) (by simpa [φ, extChartAt_source] using hR_src)).comp hfR
    have h1 := hfL.eventually ((isOpen_extChartAt_source q).mem_nhds hL_src)
    have h2 := hφL.eventually (Metric.isOpen_ball.mem_nhds hL_ball)
    have h3 : ∀ᶠ x in 𝓝 p,
        η⁻¹ • (φ q - φ (maximalMFlow V (t₀ - η, x))) ∈ Metric.ball w₀ δ :=
      (((continuousAt_const.sub hφL).const_smul η⁻¹)).eventually
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (half_le_self hδ.le) hL_slope))
    have h4 := hfR.eventually ((isOpen_extChartAt_source q).mem_nhds hR_src)
    have h5 := hφR.eventually (Metric.isOpen_ball.mem_nhds hR_ball)
    have h6 : ∀ᶠ x in 𝓝 p,
        η⁻¹ • (φ (maximalMFlow V (t₀ + η, x)) - φ q) ∈ Metric.ball w₀ δ :=
      (((hφR.sub continuousAt_const).const_smul η⁻¹)).eventually
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (half_le_self hδ.le) hR_slope))
    filter_upwards [h1, h2, h3, h4, h5, h6] with x a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  filter_upwards [hU_ev] with x ⟨hxL_src, hxL_ball, hxL_slope, hxR_src, hxR_ball, hxR_slope⟩
  set tx : ℝ := -S.cauchyTime hf hexh hC x
  have htxC : maximalMFlow V (tx, x) ∈ C := (S.cauchyProj hf hexh hC x).2
  have hgt : t₀ - η < tx := by
    by_contra hle
    push Not at hle
    have hq_ball : φ q ∈ Metric.ball (φ q) r := Metric.mem_ball_self hr
    have hslope_eq : (t₀ - (t₀ - η))⁻¹ • (φ q - φ (maximalMFlow V (t₀ - η, x))) =
        η⁻¹ • (φ q - φ (maximalMFlow V (t₀ - η, x))) := by ring_nf
    obtain ⟨hσa, hσb, hσ⟩ := S.isFutureTimelikeCurveOn_chartSegment hr_sub hxL_ball hq_ball
      (by linarith : t₀ - η < t₀) (fun z hz ↦ hcone z hz _ (hslope_eq ▸ hxL_slope))
    dsimp only at hσa hσb
    obtain ⟨γ_ext, hγ_Icc, hγ_le, _, hγ_curve, hγ_inext⟩ :=
      S.exists_inextendible_extension_of_isFutureTimelikeCurveOn hf hexh hσ
    have hhit1 : γ_ext t₀ ∈ C := by
      rw [hγ_Icc ⟨by linarith, le_rfl⟩]
      dsimp only
      rw [hσb, extChartAt_to_inv q]
      exact hqC
    have hhit2 : γ_ext tx ∈ C := by
      rw [hγ_le tx hle, hσa, φ.left_inv hxL_src,
        maximalMFlow_add hV1 (hdom (t₀ - η) x) (hdom (tx - (t₀ - η) + (t₀ - η)) x)]
      simpa [sub_add_cancel] using htxC
    obtain ⟨t_u, _, huniq⟩ := hC γ_ext hγ_curve hγ_inext
    have h1 := huniq t₀ hhit1
    have h2 := huniq tx hhit2
    linarith
  have hlt : tx < t₀ + η := by
    by_contra hge
    push Not at hge
    have hq_ball : φ q ∈ Metric.ball (φ q) r := Metric.mem_ball_self hr
    have hslope_eq : (t₀ + η - t₀)⁻¹ • (φ (maximalMFlow V (t₀ + η, x)) - φ q) =
        η⁻¹ • (φ (maximalMFlow V (t₀ + η, x)) - φ q) := by ring_nf
    obtain ⟨hσa, hσb, hσ⟩ := S.isFutureTimelikeCurveOn_chartSegment hr_sub hq_ball hxR_ball
      (by linarith : t₀ < t₀ + η) (fun z hz ↦ hcone z hz _ (hslope_eq ▸ hxR_slope))
    dsimp only at hσa hσb
    obtain ⟨γ_ext, hγ_Icc, _, hγ_ge, hγ_curve, hγ_inext⟩ :=
      S.exists_inextendible_extension_of_isFutureTimelikeCurveOn hf hexh hσ
    have hhit1 : γ_ext t₀ ∈ C := by
      rw [hγ_Icc ⟨le_rfl, by linarith⟩]
      dsimp only
      rw [hσa, extChartAt_to_inv q]
      exact hqC
    have hhit2 : γ_ext tx ∈ C := by
      rw [hγ_ge tx hge, hσb, φ.left_inv hxR_src,
        maximalMFlow_add hV1 (hdom (t₀ + η) x) (hdom (tx - (t₀ + η) + (t₀ + η)) x)]
      simpa [sub_add_cancel] using htxC
    obtain ⟨t_u, _, huniq⟩ := hC γ_ext hγ_curve hγ_inext
    have h1 := huniq t₀ hhit1
    have h2 := huniq tx hhit2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Topological Cauchy splitting `C × ℝ ≃ₜ M`.** The flow of `completeTimelikeField S f`
maps `C × ℝ` homeomorphically onto `M`. -/
def cauchySplittingHomeomorph [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {C : Set M} (hC : S.IsCauchyHypersurface C) : C × ℝ ≃ₜ M where
  toFun q := maximalMFlow (S.completeTimelikeField f) (q.2, (q.1 : M))
  invFun p := (S.cauchyProj hf hexh hC p, S.cauchyTime hf hexh hC p)
  left_inv q := Prod.ext (S.cauchyProj_maximalMFlow hf hexh hC q.2 q.1)
    (S.cauchyTime_maximalMFlow hf hexh hC q.2 q.1)
  right_inv p := S.maximalMFlow_cauchyTime_cauchyProj hf hexh hC p
  continuous_toFun := by
    have hV1 : CMDiff 1 (T% (S.completeTimelikeField f)) :=
      (S.contMDiff_completeTimelikeField hf).of_le (by simp)
    have hflow : Continuous (maximalMFlow (S.completeTimelikeField f)) :=
      continuousOn_univ.mp ((continuousOn_maximalMFlow hV1).mono fun q _ ↦ by
        rw [mem_maximalMFlowDomain,
          S.maximalMIntegralCurveDomain_completeTimelikeField_eq_univ hf hexh q.2]
        exact mem_univ q.1)
    exact hflow.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  continuous_invFun := by
    have hV1 : CMDiff 1 (T% (S.completeTimelikeField f)) :=
      (S.contMDiff_completeTimelikeField hf).of_le (by simp)
    have hflow : Continuous (maximalMFlow (S.completeTimelikeField f)) :=
      continuousOn_univ.mp ((continuousOn_maximalMFlow hV1).mono fun q _ ↦ by
        rw [mem_maximalMFlowDomain,
          S.maximalMIntegralCurveDomain_completeTimelikeField_eq_univ hf hexh q.2]
        exact mem_univ q.1)
    have hτ := S.continuous_cauchyTime hf hexh hC
    refine Continuous.prodMk ?_ hτ
    exact (hflow.comp (hτ.neg.prodMk continuous_id)).subtype_mk _

/-- Characterization of points on the Cauchy hypersurface `C` by the vanishing of `cauchyTime`. -/
theorem cauchyTime_eq_zero_iff [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {C : Set M} (hC : S.IsCauchyHypersurface C) (p : M) :
    S.cauchyTime hf hexh hC p = 0 ↔ p ∈ C := by
  constructor
  · intro h0
    have hmem := (S.cauchyProj hf hexh hC p).2
    simpa [cauchyProj, h0, maximalMFlow_zero] using hmem
  · intro hp
    have h := S.cauchyTime_unique hf hexh hC
      (show maximalMFlow (S.completeTimelikeField f) (0, p) ∈ C by simpa [maximalMFlow_zero])
    linarith

theorem chronologicalFuture_cauchy_eq [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {C : Set M} (hC : S.IsCauchyHypersurface C) :
    S.chronologicalFuture C = {p : M | 0 < S.cauchyTime hf hexh hC p} := by
  ext p
  simp only [chronologicalFuture, mem_ofPred_eq]
  constructor
  · rintro ⟨c, hcC, γ, a, b, hγa, hγb, hγ⟩
    obtain ⟨η, hη_Icc, _, hη_ge, hη_curve, hη_inext⟩ :=
      S.exists_inextendible_extension_of_isFutureTimelikeCurveOn hf hexh hγ
    by_contra hle
    push Not at hle
    set t₁ : ℝ := -S.cauchyTime hf hexh hC p
    have ht₁ : 0 ≤ t₁ := neg_nonneg.mpr hle
    have hhit1 : η a ∈ C := by rw [hη_Icc ⟨le_rfl, hγ.1.le⟩, hγa]; exact hcC
    have hhit2 : η (b + t₁) ∈ C := by
      rw [hη_ge (b + t₁) (by linarith), add_sub_cancel_left, hγb]
      exact (S.cauchyProj hf hexh hC p).2
    obtain ⟨t_u, _, huniq⟩ := hC η hη_curve hη_inext
    have h1 := huniq a hhit1
    have h2 := huniq (b + t₁) hhit2
    linarith [hγ.1]
  · intro hpos
    set V := S.completeTimelikeField f
    set c := S.cauchyProj hf hexh hC p
    set τ := S.cauchyTime hf hexh hC p
    have hcurve := (S.isFutureTimelikeCurve_completeTimelikeField hf hexh (c : M)).on_Icc hpos
    refine ⟨(c : M), c.2, maximalMIntegralCurve V (c : M), 0, τ,
      maximalMIntegralCurve_zero V (c : M), ?_, hcurve⟩
    exact S.maximalMFlow_cauchyTime_cauchyProj hf hexh hC p

theorem chronologicalPast_cauchy_eq [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {C : Set M} (hC : S.IsCauchyHypersurface C) :
    S.chronologicalPast C = {p : M | S.cauchyTime hf hexh hC p < 0} := by
  ext p
  simp only [chronologicalPast, mem_ofPred_eq]
  constructor
  · rintro ⟨c, hcC, γ, a, b, hγa, hγb, hγ⟩
    obtain ⟨η, hη_Icc, hη_le, _, hη_curve, hη_inext⟩ :=
      S.exists_inextendible_extension_of_isFutureTimelikeCurveOn hf hexh hγ
    by_contra hge
    push Not at hge
    set t₁ : ℝ := -S.cauchyTime hf hexh hC p
    have ht₁ : t₁ ≤ 0 := neg_nonpos.mpr hge
    have hhit1 : η b ∈ C := by rw [hη_Icc ⟨hγ.1.le, le_rfl⟩, hγb]; exact hcC
    have hhit2 : η (a + t₁) ∈ C := by
      rw [hη_le (a + t₁) (by linarith), add_sub_cancel_left, hγa]
      exact (S.cauchyProj hf hexh hC p).2
    obtain ⟨t_u, _, huniq⟩ := hC η hη_curve hη_inext
    have h1 := huniq b hhit1
    have h2 := huniq (a + t₁) hhit2
    linarith [hγ.1]
  · intro hneg
    set V := S.completeTimelikeField f
    set c := S.cauchyProj hf hexh hC p
    set τ := S.cauchyTime hf hexh hC p
    have hcurve := (S.isFutureTimelikeCurve_completeTimelikeField hf hexh (c : M)).on_Icc hneg
    refine ⟨(c : M), c.2, maximalMIntegralCurve V (c : M), τ, 0, ?_,
      maximalMIntegralCurve_zero V (c : M), hcurve⟩
    exact S.maximalMFlow_cauchyTime_cauchyProj hf hexh hC p

/-- No future-directed timelike curve can go from `{τ ≥ 0}` to `{τ ≤ 0}`. -/
theorem cauchyTime_lt_of_chronologicallyPrecedes [T2Space M] [I.Boundaryless]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {C : Set M} (hC : S.IsCauchyHypersurface C) {x y : M}
    (hxy : S.ChronologicallyPrecedes x y) :
    (0 ≤ S.cauchyTime hf hexh hC x → 0 < S.cauchyTime hf hexh hC y) ∧
    (S.cauchyTime hf hexh hC y ≤ 0 → S.cauchyTime hf hexh hC x < 0) := by
  constructor
  · intro hx
    have hprec : y ∈ S.chronologicalFuture C := by
      rcases eq_or_lt_of_le hx with h0 | hpos
      · exact ⟨x, (S.cauchyTime_eq_zero_iff hf hexh hC x).mp h0.symm, hxy⟩
      · have hxF : x ∈ S.chronologicalFuture C := by
          rw [S.chronologicalFuture_cauchy_eq hf hexh hC]; exact hpos
        obtain ⟨c, hc, hcx⟩ := hxF
        exact ⟨c, hc, hcx.trans hxy⟩
    rw [S.chronologicalFuture_cauchy_eq hf hexh hC] at hprec
    exact hprec
  · intro hy
    have hprec : x ∈ S.chronologicalPast C := by
      rcases eq_or_lt_of_le hy with h0 | hneg
      · exact ⟨y, (S.cauchyTime_eq_zero_iff hf hexh hC y).mp h0, hxy⟩
      · have hyP : y ∈ S.chronologicalPast C := by
          rw [S.chronologicalPast_cauchy_eq hf hexh hC]; exact hneg
        obtain ⟨c, hc, hyc⟩ := hyP
        exact ⟨c, hc, hxy.trans hyc⟩
    rw [S.chronologicalPast_cauchy_eq hf hexh hC] at hprec
    exact hprec

/-- In a spacetime admitting a Cauchy hypersurface `C`, no nonempty compact set `K` is contained in
its own chronological future `I⁺(K)`. -/
theorem exists_notMem_chronologicalFuture_of_isCompact [T2Space M] [I.Boundaryless]
    {C : Set M} (hC : S.IsCauchyHypersurface C) {K : Set M} (hK : IsCompact K)
    (hKne : K.Nonempty) : ∃ x ∈ K, x ∉ S.chronologicalFuture K := by
  by_contra h
  push Not at h
  have hcov : K ⊆ ⋃ x ∈ K, S.chronologicalFuture {x} := by
    intro y hy
    obtain ⟨x, hxK, hxy⟩ := h y hy
    exact mem_biUnion hxK ⟨x, rfl, hxy⟩
  obtain ⟨F, hFK, hFfin, hFcov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ S.isOpen_chronologicalFuture {x}) hcov
  have hFne : F.Nonempty := by
    obtain ⟨y, hy⟩ := hKne
    obtain ⟨x, hxF, _⟩ := mem_iUnion₂.mp (hFcov hy)
    exact ⟨x, hxF⟩
  have hpred : ∀ y : F, ∃ x : F, S.ChronologicallyPrecedes (x : M) (y : M) := fun y ↦ by
    obtain ⟨x, hxF, x', hx', hxy⟩ := mem_iUnion₂.mp (hFcov (hFK y.2))
    rw [mem_singleton_iff] at hx'
    rw [hx'] at hxy
    exact ⟨⟨x, hxF⟩, hxy⟩
  choose g hg using hpred
  obtain ⟨y₀⟩ : Nonempty F := hFne.to_subtype
  have : Finite F := hFfin.to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ g^[n] y₀)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hchain : ∀ k : ℕ, ∀ z : F, S.ChronologicallyPrecedes (g^[k + 1] z : M) (z : M) := by
    intro k
    induction k with
    | zero => intro z; simpa using hg z
    | succ k ih =>
      intro z
      have h1 := hg (g^[k + 1] z)
      have h2 := ih z
      simpa [Function.iterate_succ_apply'] using h1.trans h2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hloop : S.ChronologicallyPrecedes (g^[i + m + 1] y₀ : M) (g^[i] y₀ : M) := by
    have h := hchain m (g^[i] y₀)
    have hiter : g^[m + 1] (g^[i] y₀) = g^[i + m + 1] y₀ := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rwa [hiter] at h
  rw [← heq] at hloop
  exact S.not_chronologicallyPrecedes_self hC _ hloop

/-- **Topological half of Penrose's singularity theorem.** Let `(M, g)` be a connected, Hausdorff,
second-countable smooth spacetime without boundary with a noncompact Cauchy hypersurface `C`, and
let `K ⊆ M` be nonempty and compact. Then the frontier `∂ I⁺(K)` of the chronological future of
`K` is nonempty and noncompact. -/
theorem not_isCompact_frontier_chronologicalFuture [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [I.Boundaryless]
    {C : Set M} (hC : S.IsCauchyHypersurface C) (hCnc : ¬ IsCompact C)
    {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty) :
    (frontier (S.chronologicalFuture K)).Nonempty ∧
      ¬ IsCompact (frontier (S.chronologicalFuture K)) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨f, hf, -, hexh⟩ := exists_contMDiff_pos_isCompact_preimage_Iic I M
  set V := S.completeTimelikeField f
  set Ψ : C × ℝ ≃ₜ M := S.cauchySplittingHomeomorph hf hexh hC
  have hIopen : IsOpen (S.chronologicalFuture K) := S.isOpen_chronologicalFuture K
  have hIne : (S.chronologicalFuture K).Nonempty := by
    obtain ⟨k, hk⟩ := hKne
    refine ⟨maximalMFlow V (1, k), k, hk, maximalMIntegralCurve V k, 0, 1,
      maximalMIntegralCurve_zero V k, rfl,
      (S.isFutureTimelikeCurve_completeTimelikeField hf hexh k).on_Icc zero_lt_one⟩
  have hInu : S.chronologicalFuture K ≠ univ := by
    obtain ⟨k, hk, hnot⟩ := S.exists_notMem_chronologicalFuture_of_isCompact hC hK hKne
    intro huniv
    exact hnot (huniv.symm ▸ mem_univ k)
  have hFne : (frontier (S.chronologicalFuture K)).Nonempty :=
    nonempty_frontier_iff.mpr ⟨hIne, hInu⟩
  refine ⟨hFne, ?_⟩
  have : PreconnectedSpace C := by
    have hsurj : Function.Surjective (Prod.fst ∘ Ψ.symm) := fun c ↦ ⟨Ψ (c, 0), by simp⟩
    have hcont : Continuous (Prod.fst ∘ Ψ.symm) := continuous_fst.comp Ψ.symm.continuous
    refine preconnectedSpace_iff_univ.mpr ?_
    rw [← hsurj.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ hcont.continuousOn
  have : NoncompactSpace C := ⟨fun hc ↦ hCnc (isCompact_iff_isCompact_univ.mpr hc)⟩
  set s : Set (C × ℝ) := Ψ ⁻¹' S.chronologicalFuture K
  have hs_fr : frontier s = Ψ ⁻¹' frontier (S.chronologicalFuture K) :=
    (Ψ.preimage_frontier (S.chronologicalFuture K)).symm
  have hs_ne : (frontier s).Nonempty := by
    obtain ⟨p, hp⟩ := hFne
    exact ⟨Ψ.symm p, by rw [hs_fr]; simpa using hp⟩
  have hcross : ∀ q ∈ frontier s, (∃ t : ℝ, (q.1, t) ∈ interior s) ∧
      (∃ t : ℝ, (q.1, t) ∈ interior sᶜ) := by
    intro q hq
    have hp : Ψ q ∈ frontier (S.chronologicalFuture K) := by
      rwa [hs_fr, mem_preimage] at hq
    have hfwd : (q.1, q.2 + 1) ∈ interior s := by
      have hsopen : IsOpen s := hIopen.preimage Ψ.continuous
      rw [hsopen.interior_eq]
      change Ψ (q.1, q.2 + 1) ∈ S.chronologicalFuture K
      have hp_prec : S.ChronologicallyPrecedes (Ψ q) (Ψ (q.1, q.2 + 1)) :=
        ⟨maximalMIntegralCurve V (q.1 : M), q.2, q.2 + 1, rfl, rfl,
          (S.isFutureTimelikeCurve_completeTimelikeField hf hexh (q.1 : M)).on_Icc (by linarith)⟩
      have hIpast_mem : S.chronologicalPast {Ψ (q.1, q.2 + 1)} ∈ 𝓝 (Ψ q) :=
        (S.isOpen_chronologicalPast _).mem_nhds ⟨Ψ (q.1, q.2 + 1), rfl, hp_prec⟩
      obtain ⟨z, hzP, k, hkK, hkz⟩ := mem_closure_iff_nhds.mp hp.1 _ hIpast_mem
      obtain ⟨_, rfl, hzp⟩ := hzP
      exact ⟨k, hkK, hkz.trans hzp⟩
    have hbwd : (q.1, q.2 - 1) ∈ interior sᶜ := by
      rw [interior_compl]
      have hcl : closure s = Ψ ⁻¹' closure (S.chronologicalFuture K) :=
        (Ψ.preimage_closure (S.chronologicalFuture K)).symm
      rw [hcl, mem_compl_iff, mem_preimage]
      intro hmem_cl
      have hprec : S.ChronologicallyPrecedes (Ψ (q.1, q.2 - 1)) (Ψ q) :=
        ⟨maximalMIntegralCurve V (q.1 : M), q.2 - 1, q.2, rfl, rfl,
          (S.isFutureTimelikeCurve_completeTimelikeField hf hexh (q.1 : M)).on_Icc (by linarith)⟩
      have hIpast_mem : S.chronologicalPast {Ψ q} ∈ 𝓝 (Ψ (q.1, q.2 - 1)) :=
        (S.isOpen_chronologicalPast _).mem_nhds ⟨Ψ q, rfl, hprec⟩
      obtain ⟨z, hzP, k, hkK, hkz⟩ := mem_closure_iff_nhds.mp hmem_cl _ hIpast_mem
      obtain ⟨_, rfl, hzp⟩ := hzP
      apply hp.2
      rw [hIopen.interior_eq]
      exact ⟨k, hkK, hkz.trans hzp⟩
    exact ⟨⟨q.2 + 1, hfwd⟩, ⟨q.2 - 1, hbwd⟩⟩
  have hnot_s := not_isCompact_frontier_of_fiberwise_crossing hs_ne hcross
  intro hc
  have hpre_eq : Ψ ⁻¹' frontier (S.chronologicalFuture K) =
      Ψ.symm '' frontier (S.chronologicalFuture K) := by
    ext q
    constructor
    · intro hq; exact ⟨Ψ q, hq, Ψ.symm_apply_apply q⟩
    · rintro ⟨p, hp, rfl⟩; simpa using hp
  exact hnot_s (by rw [hs_fr, hpre_eq]; exact hc.image Ψ.symm.continuous)

end Spacetime

end Lorentzian
