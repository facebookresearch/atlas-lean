/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Connection

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.SmoothDependence

/-!
# Geodesic ODE in charts, maximal geodesic flow, and smooth exponential map

For a Hausdorff, boundaryless smooth spacetime `S : Lorentzian.Spacetime I M`, this file
establishes the equivalence between `S.IsGeodesicVelocityCurveOn` and the second-order chart ODE
`α'' + Γ_q(α)(α', α') = 0`, proves conservation of causal character and uniqueness of geodesics,
constructs the `C^∞` local chart geodesic flow via bump-cutoff global Lipschitz extension and
`ODE.contDiffOn_solutions`, and glues local flows into the global maximal geodesic velocity curve
`S.maxGeo p` on its open maximal interval `S.geoDomain p`.

## Main definitions and results

* `Lorentzian.Spacetime.isGeodesicVelocityCurveOn_iff_coord`: exact equivalence in any chart
  between `S.IsGeodesicVelocityCurveOn u s` and `α' = v`, `v' = -Γ_q(α)(v, v)`.
* `Lorentzian.Spacetime.g_const_of_isGeodesicVelocityCurveOn`,
  `Lorentzian.Spacetime.isFutureNull_of_isGeodesicVelocityCurveOn`,
  `Lorentzian.Spacetime.isFutureTimelike_of_isGeodesicVelocityCurveOn`: conservation of Lorentzian
  speed and future-directed causal character along geodesics.
* `Lorentzian.Spacetime.isGeodesicVelocityCurveOn_unique`: uniqueness of geodesic velocity curves
  with a prescribed value at a point of a connected interval.
* `Lorentzian.Spacetime.exists_chartGeodesicFlow`: `C^∞` local chart geodesic flow around any
  `(x₀, v₀)` (and on `(-2, 2)` around `(φ q, 0)`).
* `Lorentzian.Spacetime.geoDomain`, `Lorentzian.Spacetime.maxGeo`: maximal open interval and
  maximal geodesic velocity curve through `p : TangentBundle I M`, with flow law, openness of
  `geoFlowDomain`, and smooth dependence on `(t, p)`.
* `Lorentzian.Spacetime.Ici_subset_geoDomain_of_isGeodesicVelocityCurveOn`: any geodesic defined on
  `[0, ∞)` agrees with `maxGeo` on `[0, ∞)`, with `[0, ∞) ⊆ geoDomain`.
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
  (S : Spacetime I M)

/-! ### Link between `IsGeodesicVelocityCurveOn`, `HasCovDerivAlong`, and the chart ODE -/

/-- A geodesic velocity curve `u` on `s` has `0` as the covariant derivative of `t ↦ (u t).snd`
along `t ↦ (u t).proj` on `s`. -/
theorem IsGeodesicVelocityCurveOn.hasCovDerivAlong {S : Spacetime I M}
    {u : ℝ → TangentBundle I M} {s : Set ℝ}
    (hu : S.IsGeodesicVelocityCurveOn u s) (hs : UniqueDiffOn ℝ s) :
    S.HasCovDerivAlong (fun r ↦ (u r).proj) (fun r ↦ (u r).snd) (fun _ ↦ 0) s := by
  refine ⟨fun t ht ↦ (hu.hasMFDerivWithinAt_proj t ht).mdifferentiableWithinAt,
    fun t ht W hW ↦ ?_⟩
  have hmf : mfderivWithin 𝓘(ℝ, ℝ) I (fun r ↦ (u r).proj) s t (1 : ℝ) = (u t).snd := by
    rw [(hu.hasMFDerivWithinAt_proj t ht).mfderivWithin (hs t ht).uniqueMDiffWithinAt]
    exact one_smul ℝ (u t).snd
  rw [hmf, map_zero, zero_apply, zero_add]
  exact hu.hasDerivWithinAt_g t ht W hW

/-- **Exact equivalence between `IsGeodesicVelocityCurveOn` and the chart geodesic ODE.**
When `(u t).proj ∈ (chartAt H q).source` for all `t ∈ s` (`UniqueDiffOn ℝ s`), writing
`α t = extChartAt I q (u t).proj` and `v t = triv_q (u t).snd`, `u` is a geodesic velocity curve
on `s` iff `α'(t) = v t` and `v'(t) = -Γ_q(α t)(v t, v t)` within `s` for all `t ∈ s`. -/
theorem isGeodesicVelocityCurveOn_iff_coord [I.Boundaryless] {q : M}
    {u : ℝ → TangentBundle I M} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hsrc : ∀ t ∈ s, (u t).proj ∈ (chartAt H q).source) :
    S.IsGeodesicVelocityCurveOn u s ↔
      let α : ℝ → E := fun t ↦ extChartAt I q (u t).proj
      let v : ℝ → E := fun t ↦
        (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ (u t).proj (u t).snd
      (∀ t ∈ s, HasDerivWithinAt α (v t) s t) ∧
      (∀ t ∈ s, HasDerivWithinAt v (-S.christoffel q (α t) (v t) (v t)) s t) := by
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  set γ : ℝ → M := fun t ↦ (u t).proj
  set α : ℝ → E := φ ∘ γ
  set v : ℝ → E := fun t ↦ e.continuousLinearMapAt ℝ (γ t) (u t).snd
  have hbase (t : ℝ) (ht : t ∈ s) : γ t ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc t ht
  have hα_target (t : ℝ) (ht : t ∈ s) : α t ∈ φ.target :=
    φ.map_source (by simpa [φ, extChartAt_source] using hsrc t ht)
  have hφ_inv (t : ℝ) (ht : t ∈ s) : φ.symm (α t) = γ t :=
    φ.left_inv (by simpa [φ, extChartAt_source] using hsrc t ht)
  have hinv_v (t : ℝ) (ht : t ∈ s) : e.symmL ℝ (γ t) (v t) = (u t).snd := by
    dsimp [v]
    rw [Trivialization.symmL_apply e (hbase t ht),
      e.continuousLinearMapAt_apply_of_mem ℝ (hbase t ht)]
    exact e.symm_apply_apply_mk (hbase t ht) (u t).snd
  constructor
  · intro hu
    have hcov := hu.hasCovDerivAlong hs
    obtain ⟨_, hv_ode⟩ := (S.hasCovDerivAlong_iff_coord hs hsrc).mp hcov
    have hα_hd : ∀ t ∈ s, HasDerivWithinAt α (v t) s t := by
      intro t ht
      have hφd : HasMFDerivAt I 𝓘(ℝ, E) φ (γ t) (e.continuousLinearMapAt ℝ (γ t)) := by
        refine (hasMFDerivAt_extChartAt (I := I) (hsrc t ht)).congr_mfderiv ?_
        ext w
        rw [mfderiv_chartAt_eq_tangentCoordChange (hsrc t ht),
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (hsrc t ht)]
      have hcomp := hφd.comp_hasMFDerivWithinAt t (hu.hasMFDerivWithinAt_proj t ht)
      have hfd : HasFDerivWithinAt α
          (e.continuousLinearMapAt ℝ (γ t) ∘L toSpanSingleton ℝ (u t).snd) s t :=
        hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hcomp
      simpa [v] using hfd.hasDerivWithinAt
    refine ⟨hα_hd, fun t ht ↦ ?_⟩
    have h1 := hv_ode t ht
    dsimp only at h1
    rw [(hα_hd t ht).derivWithin (hs t ht), map_zero, zero_sub] at h1
    exact h1
  · rintro ⟨hα_hd, hv_hd⟩
    have hproj : ∀ t ∈ s, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ s t (toSpanSingleton ℝ (u t).snd) := by
      intro t ht
      have hsymm_mf : HasMFDerivAt 𝓘(ℝ, E) I φ.symm (α t) (e.symmL ℝ (γ t)) := by
        have hmd : MDiffAt φ.symm (α t) :=
          ((contMDiffOn_extChartAt_symm (I := I) (n := 1) q).contMDiffAt
            ((isOpen_extChartAt_target q).mem_nhds (hα_target t ht))).mdifferentiableAt one_ne_zero
        refine hmd.hasMFDerivAt.congr_mfderiv ?_
        have hcomp_id := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I)
          (hα_target t ht)
        rw [I.range_eq_univ, mfderivWithin_univ, hφ_inv t ht] at hcomp_id
        have hφ_eq : mfderiv I 𝓘(ℝ, E) φ (γ t) = e.continuousLinearMapAt ℝ (γ t) := by
          rw [(hasMFDerivAt_extChartAt (I := I) (hsrc t ht)).mfderiv]
          ext w
          rw [mfderiv_chartAt_eq_tangentCoordChange (hsrc t ht),
            TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (hsrc t ht)]
        ext w
        have hL : e.continuousLinearMapAt ℝ (γ t) ((mfderiv 𝓘(ℝ, E) I φ.symm (α t)) w) = w := by
          rw [← hφ_eq]
          exact congrArg (fun f ↦ f w) hcomp_id
        have hinv (ξ : TangentSpace I (γ t)) :
            e.symmL ℝ (γ t) (e.continuousLinearMapAt ℝ (γ t) ξ) = ξ := by
          rw [Trivialization.symmL_apply e (hbase t ht),
            e.continuousLinearMapAt_apply_of_mem ℝ (hbase t ht)]
          exact e.symm_apply_apply_mk (hbase t ht) ξ
        exact (hinv _).symm.trans (congrArg (e.symmL ℝ (γ t)) hL)
      have hcomp := hsymm_mf.comp_hasMFDerivWithinAt t
        (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr (hα_hd t ht).hasFDerivWithinAt)
      have hcomp' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (φ.symm ∘ α) s t (toSpanSingleton ℝ (u t).snd) :=
        by
        refine hcomp.congr_mfderiv ?_
        ext
        change e.symmL ℝ (γ t) (toSpanSingleton ℝ (v t) (1 : ℝ)) =
          toSpanSingleton ℝ (u t).snd (1 : ℝ)
        simp [hinv_v t ht]
      exact hcomp'.congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ (hφ_inv r hr).symm)
        (hφ_inv t ht).symm
    have hcov : S.HasCovDerivAlong γ (fun r ↦ (u r).snd) (fun _ ↦ 0) s := by
      rw [S.hasCovDerivAlong_iff_coord hs hsrc]
      refine ⟨fun t ht ↦ (hα_hd t ht).differentiableWithinAt, fun t ht ↦ ?_⟩
      have hαd : derivWithin (extChartAt I q ∘ fun r ↦ (u r).proj) s t = v t :=
        (hα_hd t ht).derivWithin (hs t ht)
      dsimp only
      rw [hαd, map_zero, zero_sub]
      exact hv_hd t ht
    refine ⟨hproj, fun t ht W hW ↦ ?_⟩
    have hmf : mfderivWithin 𝓘(ℝ, ℝ) I γ s t (1 : ℝ) = (u t).snd := by
      rw [(hproj t ht).mfderivWithin (hs t ht).uniqueMDiffWithinAt]
      exact one_smul ℝ (u t).snd
    have h1 := hcov.hasDerivWithinAt_g t ht W hW
    rwa [hmf, map_zero, zero_apply, zero_add] at h1

/-! ### Conservation of Lorentzian speed, scaling, shifting, and uniqueness -/

/-- Monotonicity of `IsGeodesicVelocityCurveOn` to subsets. -/
theorem IsGeodesicVelocityCurveOn.mono {S : Spacetime I M}
    {u : ℝ → TangentBundle I M} {s t : Set ℝ}
    (hu : S.IsGeodesicVelocityCurveOn u s) (hts : t ⊆ s) :
    S.IsGeodesicVelocityCurveOn u t :=
  ⟨fun r hr ↦ (hu.hasMFDerivWithinAt_proj r (hts hr)).mono hts,
    fun r hr W hW ↦ (hu.hasDerivWithinAt_g r (hts hr) W hW).mono hts⟩

/-- Continuity of the velocity curve `u : ℝ → TM` on any interval `s` (`UniqueDiffOn ℝ s`). -/
theorem IsGeodesicVelocityCurveOn.continuousOn [I.Boundaryless] {S : Spacetime I M}
    {u : ℝ → TangentBundle I M} {s : Set ℝ}
    (hu : S.IsGeodesicVelocityCurveOn u s) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn u s := by
  intro t₀ ht₀
  set q := (u t₀).proj
  have hproj_cont : ContinuousWithinAt (fun r ↦ (u r).proj) s t₀ :=
    (hu.hasMFDerivWithinAt_proj t₀ ht₀).continuousWithinAt
  have hU_mem : (fun r ↦ (u r).proj) ⁻¹' (chartAt H q).source ∈ 𝓝[s] t₀ :=
    hproj_cont.preimage_mem_nhdsWithin (chart_source_mem_nhds H q)
  obtain ⟨U, hUopen, ht₀U, hUsub⟩ := mem_nhdsWithin.mp hU_mem
  set s' : Set ℝ := s ∩ U
  have hs'_uniq : UniqueDiffOn ℝ s' := fun r hr ↦ (hs r hr.1).inter (hUopen.mem_nhds hr.2)
  have hsrc : ∀ r ∈ s', (u r).proj ∈ (chartAt H q).source := fun r hr ↦ hUsub ⟨hr.2, hr.1⟩
  obtain ⟨_, hv_hd⟩ := (S.isGeodesicVelocityCurveOn_iff_coord hs'_uniq hsrc).mp
    (hu.mono inter_subset_left)
  have hv_cont : ContinuousWithinAt
      (fun r ↦ (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ (u r).proj (u r).snd)
      s' t₀ := (hv_hd t₀ ⟨ht₀, ht₀U⟩).continuousWithinAt
  have hebase : (u t₀).proj ∈ (trivializationAt E (TangentSpace I) q).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' q
  have hsec_cont : ContinuousWithinAt
      (fun r ↦ (trivializationAt E (TangentSpace I) q (u r)).2) s' t₀ := by
    refine hv_cont.congr ?_ ?_
    · intro r hr
      have hrbase : (u r).proj ∈ (trivializationAt E (TangentSpace I) q).baseSet := by
        simpa [TangentBundle.trivializationAt_baseSet] using hsrc r hr
      exact ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem ℝ
        hrbase (u r).snd).symm
    · exact ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem ℝ
        hebase (u t₀).snd).symm
  have hu_src : u t₀ ∈ (trivializationAt E (TangentSpace I) q).source := by
    simpa [(trivializationAt E (TangentSpace I) q).source_eq] using hebase
  have hu_src_mem : u ⁻¹' (trivializationAt E (TangentSpace I) q).source ∈ 𝓝[s'] t₀ := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [(trivializationAt E (TangentSpace I) q).source_eq]
    simpa [TangentBundle.trivializationAt_baseSet] using hsrc r hr
  have hu_s' : ContinuousWithinAt u s' t₀ := by
    rw [(trivializationAt E (TangentSpace I)
      q).toOpenPartialHomeomorph.continuousWithinAt_iff_continuousWithinAt_comp_left
      hu_src hu_src_mem]
    have hcomp_eq : EqOn (fun r ↦ ((u r).proj, (trivializationAt E (TangentSpace I) q (u r)).2))
        (↑(trivializationAt E (TangentSpace I) q).toOpenPartialHomeomorph ∘ u) s' := by
      intro r hr
      have hrbase : (u r).proj ∈ (trivializationAt E (TangentSpace I) q).baseSet := by
        simpa [TangentBundle.trivializationAt_baseSet] using hsrc r hr
      exact (trivializationAt E (TangentSpace I) q).mk_proj_snd
        (by simpa [(trivializationAt E (TangentSpace I) q).source_eq] using hrbase)
    exact ((hproj_cont.mono inter_subset_left).prodMk hsec_cont).congr
      (fun r hr ↦ hcomp_eq hr) (hcomp_eq ⟨ht₀, ht₀U⟩)
  exact (continuousWithinAt_inter (hUopen.mem_nhds ht₀U)).mp hu_s'

/-- **Conservation of Lorentzian speed along a geodesic:** `g(u t, u t) = g(u a, u a)` on `[a,
  b]`. -/
theorem g_const_of_isGeodesicVelocityCurveOn [I.Boundaryless]
    {u : ℝ → TangentBundle I M} {a b : ℝ} (hab : a < b)
    (hu : S.IsGeodesicVelocityCurveOn u (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    S.g (u t).proj (u t).snd (u t).snd = S.g (u a).proj (u a).snd (u a).snd :=
  S.g_const_of_parallel hab (hu.hasCovDerivAlong (uniqueDiffOn_Icc hab))
    (hu.hasCovDerivAlong (uniqueDiffOn_Icc hab)) ht

/-- **Uniqueness of geodesic velocity curves on any preconnected set `J` with `UniqueDiffOn ℝ J`.**
If `u₁, u₂` satisfy `IsGeodesicVelocityCurveOn` on `J` and `u₁ t₀ = u₂ t₀` for some `t₀ ∈ J`,
then `EqOn u₁ u₂ J`. -/
theorem isGeodesicVelocityCurveOn_unique [T2Space M] [I.Boundaryless]
    {u₁ u₂ : ℝ → TangentBundle I M} {J : Set ℝ}
    (hJconn : IsPreconnected J) (hJuniq : UniqueDiffOn ℝ J)
    (hu₁ : S.IsGeodesicVelocityCurveOn u₁ J) (hu₂ : S.IsGeodesicVelocityCurveOn u₂ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (heq : u₁ t₀ = u₂ t₀) : EqOn u₁ u₂ J := by
  have hJord : J.OrdConnected := hJconn.ordConnected
  have hcont₁ : ContinuousOn u₁ J := hu₁.continuousOn hJuniq
  have hcont₂ : ContinuousOn u₂ J := hu₂.continuousOn hJuniq
  set A : Set ℝ := {t ∈ J | u₁ t = u₂ t}
  -- `A` is relatively closed in `J` by continuity of `u₁, u₂` and `T2Space M`, `T2Space E`.
  have hA_closed : ∀ t ∈ J, t ∈ closure A → t ∈ A := by
    intro t ht hcl
    refine ⟨ht, ?_⟩
    have : (𝓝[A] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hAsub : A ⊆ J := fun _ h ↦ h.1
    have ht1 : Tendsto u₁ (𝓝[A] t) (𝓝 (u₁ t)) := (hcont₁ t ht).mono_left (nhdsWithin_mono t hAsub)
    have ht2 : Tendsto u₂ (𝓝[A] t) (𝓝 (u₂ t)) := (hcont₂ t ht).mono_left (nhdsWithin_mono t hAsub)
    have hEqA : u₁ =ᶠ[𝓝[A] t] u₂ := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hr.2
    have hproj1 : Tendsto (fun r ↦ (u₁ r).proj) (𝓝[A] t) (𝓝 (u₁ t).proj) :=
      (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.tendsto.comp ht1
    have hproj2 : Tendsto (fun r ↦ (u₂ r).proj) (𝓝[A] t) (𝓝 (u₂ t).proj) :=
      (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.tendsto.comp ht2
    have hproj_eq : (u₁ t).proj = (u₂ t).proj :=
      tendsto_nhds_unique hproj1 (hproj2.congr' (hEqA.symm.mono fun r hr ↦
        congrArg TotalSpace.proj hr))
    set e := trivializationAt E (TangentSpace I) (u₁ t).proj
    have hs1 : u₁ t ∈ e.source := by
      simpa [e.source_eq] using FiberBundle.mem_baseSet_trivializationAt' (u₁ t).proj
    have hs2 : u₂ t ∈ e.source := by
      rw [e.source_eq]
      change (u₂ t).proj ∈ e.baseSet
      rw [← hproj_eq]
      exact FiberBundle.mem_baseSet_trivializationAt' (u₁ t).proj
    have he1 : Tendsto (fun r ↦ (e (u₁ r)).2) (𝓝[A] t) (𝓝 (e (u₁ t)).2) :=
      (continuous_snd.continuousAt.comp
        (e.continuousOn.continuousAt (e.open_source.mem_nhds hs1))).tendsto.comp ht1
    have he2 : Tendsto (fun r ↦ (e (u₂ r)).2) (𝓝[A] t) (𝓝 (e (u₂ t)).2) :=
      (continuous_snd.continuousAt.comp
        (e.continuousOn.continuousAt (e.open_source.mem_nhds hs2))).tendsto.comp ht2
    have hsnd_eq : (e (u₁ t)).2 = (e (u₂ t)).2 :=
      tendsto_nhds_unique he1 (he2.congr' (hEqA.symm.mono fun r hr ↦ by rw [hr]))
    have he_eq : e (u₁ t) = e (u₂ t) := by
      rw [← e.mk_proj_snd hs1, ← e.mk_proj_snd hs2]
      exact Prod.ext hproj_eq hsnd_eq
    exact e.injOn hs1 hs2 he_eq
  -- `A` is relatively open in `J` via local Lipschitz ODE uniqueness in a chart.
  have hA_open : ∀ t₁ ∈ A, ∃ δ > 0, J ∩ ball t₁ δ ⊆ A := by
    intro t₁ ⟨ht₁J, heq₁⟩
    set q := (u₁ t₁).proj
    set φ := extChartAt I q
    set e := trivializationAt E (TangentSpace I) q
    have hq_eq : (u₂ t₁).proj = q := by rw [← heq₁]
    -- Find `δ₁ > 0` so both `u₁` and `u₂` map `J ∩ ball t₁ δ₁` into `(chartAt H q).source`.
    have hproj1 : ContinuousWithinAt (fun r ↦ (u₁ r).proj) J t₁ :=
      (hu₁.hasMFDerivWithinAt_proj t₁ ht₁J).continuousWithinAt
    have hproj2 : ContinuousWithinAt (fun r ↦ (u₂ r).proj) J t₁ :=
      (hu₂.hasMFDerivWithinAt_proj t₁ ht₁J).continuousWithinAt
    have hmem1 : (fun r ↦ (u₁ r).proj) ⁻¹' (chartAt H q).source ∈ 𝓝[J] t₁ :=
      hproj1.preimage_mem_nhdsWithin (chart_source_mem_nhds H q)
    have hmem2 : (fun r ↦ (u₂ r).proj) ⁻¹' (chartAt H q).source ∈ 𝓝[J] t₁ :=
      hproj2.preimage_mem_nhdsWithin (by rw [hq_eq]; exact chart_source_mem_nhds H q)
    obtain ⟨U₁, hU₁open, ht₁U₁, hU₁sub⟩ := mem_nhdsWithin.mp (inter_mem hmem1 hmem2)
    -- Define the smooth chart geodesic spray `F : E × E → E × E` on `φ.target ×ˢ univ`.
    let F : E × E → E × E := fun p ↦ (p.2, -S.christoffel q p.1 p.2 p.2)
    have hF_sm : ContDiffOn ℝ ∞ F (φ.target ×ˢ univ) := by
      have h1 : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.2) (φ.target ×ˢ univ) := contDiffOn_snd
      have hΓ : ContDiffOn ℝ ∞ (fun p : E × E ↦ S.christoffel q p.1) (φ.target ×ˢ univ) :=
        (S.contDiffOn_christoffel q).comp contDiffOn_fst (fun p hp ↦ hp.1)
      exact h1.prodMk (((hΓ.clm_apply h1).clm_apply h1).neg)
    -- Pick a compact ball `closedBall p₁ R ⊆ φ.target ×ˢ univ` around `p₁ = (φ q, v₁ t₁)`.
    set z₁ : ℝ → E × E := fun r ↦
      (φ (u₁ r).proj, e.continuousLinearMapAt ℝ (u₁ r).proj (u₁ r).snd)
    set z₂ : ℝ → E × E := fun r ↦
      (φ (u₂ r).proj, e.continuousLinearMapAt ℝ (u₂ r).proj (u₂ r).snd)
    have hz_eq : z₁ t₁ = z₂ t₁ := by dsimp only [z₁, z₂]; rw [heq₁]
    have hp₁_mem : z₁ t₁ ∈ φ.target ×ˢ (univ : Set E) := by
      refine ⟨?_, mem_univ _⟩
      change φ q ∈ φ.target
      exact mem_extChartAt_target q
    have hopen_prod : IsOpen (φ.target ×ˢ (univ : Set E)) :=
      (isOpen_extChartAt_target q).prod isOpen_univ
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hopen_prod (z₁ t₁) hp₁_mem
    have hcomp_ball : IsCompact (closedBall (z₁ t₁) (R / 2)) := isCompact_closedBall _ _
    have hcb_sub : closedBall (z₁ t₁) (R / 2) ⊆ φ.target ×ˢ (univ : Set E) :=
      (closedBall_subset_ball (half_lt_self hR)).trans hRsub
    have hF_lip : ∃ L : NNReal, LipschitzOnWith L F (closedBall (z₁ t₁) (R / 2)) := by
      have hDF_cont : ContinuousOn (fderiv ℝ F) (closedBall (z₁ t₁) (R / 2)) :=
        ((hF_sm.of_le (by simp)).continuousOn_fderiv_of_isOpen hopen_prod le_rfl).mono hcb_sub
      obtain ⟨C, hC⟩ := hcomp_ball.exists_bound_of_continuousOn hDF_cont
      refine ⟨⟨max C 0, le_max_right _ _⟩,
        (convex_closedBall (z₁ t₁) (R / 2)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
          (fun p hp ↦ ((hF_sm.differentiableOn (by simp) p (hcb_sub hp)).differentiableAt
            (hopen_prod.mem_nhds (hcb_sub hp))).hasFDerivAt.hasFDerivWithinAt)
          (fun p hp ↦ by
            change (‖fderiv ℝ F p‖₊ : ℝ) ≤ max C 0
            rw [coe_nnNorm]
            exact (hC p hp).trans (le_max_left _ _))⟩
    obtain ⟨L, hL⟩ := hF_lip
    have hz1_cont : ContinuousWithinAt z₁ J t₁ := by
      have hbase : ∀ᶠ r in 𝓝[J] t₁, (u₁ r).proj ∈ e.baseSet :=
        Filter.mem_of_superset hmem1 fun r hr ↦ by
          simpa [e, TangentBundle.trivializationAt_baseSet] using hr
      have h1 : ContinuousWithinAt (fun r ↦ φ (u₁ r).proj) J t₁ :=
        (continuousAt_extChartAt (I := I) q).comp_continuousWithinAt (f :=
          fun r ↦ (u₁ r).proj) hproj1
      have h2 : ContinuousWithinAt (fun r ↦
        e.continuousLinearMapAt ℝ (u₁ r).proj (u₁ r).snd) J t₁ := by
        have hs1 : u₁ t₁ ∈ e.source := by
          simpa [e.source_eq] using FiberBundle.mem_baseSet_trivializationAt' q
        have hsec : ContinuousWithinAt (fun r ↦ (e (u₁ r)).2) J t₁ :=
          (continuous_snd.continuousAt.comp
            (e.continuousOn.continuousAt (e.open_source.mem_nhds hs1))).comp_continuousWithinAt
            (hcont₁ t₁ ht₁J)
        refine hsec.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hbase] with r hr
          exact e.continuousLinearMapAt_apply_of_mem ℝ hr (u₁ r).snd
        · exact e.continuousLinearMapAt_apply_of_mem ℝ
            (FiberBundle.mem_baseSet_trivializationAt' q) (u₁ t₁).snd
      exact h1.prodMk h2
    have hz2_cont : ContinuousWithinAt z₂ J t₁ := by
      have hbase : ∀ᶠ r in 𝓝[J] t₁, (u₂ r).proj ∈ e.baseSet :=
        Filter.mem_of_superset hmem2 fun r hr ↦ by
          simpa [e, TangentBundle.trivializationAt_baseSet] using hr
      have h1 : ContinuousWithinAt (fun r ↦ φ (u₂ r).proj) J t₁ := by
        have hcontφ : ContinuousAt φ (u₂ t₁).proj := by
          rw [hq_eq]; exact continuousAt_extChartAt (I := I) q
        exact hcontφ.comp_continuousWithinAt (f := fun r ↦ (u₂ r).proj) hproj2
      have h2 : ContinuousWithinAt (fun r ↦
        e.continuousLinearMapAt ℝ (u₂ r).proj (u₂ r).snd) J t₁ := by
        have hq2base : (u₂ t₁).proj ∈ e.baseSet := by
          rw [hq_eq]; exact FiberBundle.mem_baseSet_trivializationAt' q
        have hs2 : u₂ t₁ ∈ e.source := by simpa [e.source_eq] using hq2base
        have hsec : ContinuousWithinAt (fun r ↦ (e (u₂ r)).2) J t₁ :=
          (continuous_snd.continuousAt.comp
            (e.continuousOn.continuousAt (e.open_source.mem_nhds hs2))).comp_continuousWithinAt
            (hcont₂ t₁ ht₁J)
        refine hsec.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hbase] with r hr
          exact e.continuousLinearMapAt_apply_of_mem ℝ hr (u₂ r).snd
        · exact e.continuousLinearMapAt_apply_of_mem ℝ hq2base (u₂ t₁).snd
      exact h1.prodMk h2
    have hz_mem : ∀ᶠ r in 𝓝[J] t₁,
        r ∈ U₁ ∧ z₁ r ∈ closedBall (z₁ t₁) (R / 2) ∧ z₂ r ∈ closedBall (z₁ t₁) (R / 2) := by
      have hball_mem : closedBall (z₁ t₁) (R / 2) ∈ 𝓝 (z₁ t₁) := closedBall_mem_nhds _ (half_pos hR)
      have hball_mem2 : closedBall (z₁ t₁) (R / 2) ∈ 𝓝 (z₂ t₁) := by rw [← hz_eq]; exact hball_mem
      filter_upwards [nhdsWithin_le_nhds (hU₁open.mem_nhds ht₁U₁),
        hz1_cont.eventually hball_mem, hz2_cont.eventually hball_mem2] with r hr1 hr2 hr3
      exact ⟨hr1, hr2, hr3⟩
    obtain ⟨U₂, hU₂open, ht₁U₂, hU₂sub⟩ := mem_nhdsWithin.mp hz_mem
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hU₂open t₁ ht₁U₂
    refine ⟨δ, hδ, fun t ⟨htJ, htball⟩ ↦ ⟨htJ, ?_⟩⟩
    by_cases hteq : t = t₁
    · subst hteq; exact heq₁
    have hsub_J : ∀ r ∈ Icc (min t₁ t) (max t₁ t), r ∈ J ∩ ball t₁ δ := by
      intro r hr
      have hrJ : r ∈ J := hJord.out
        (by rcases min_choice t₁ t with h | h <;> rw [h] <;> assumption)
        (by rcases max_choice t₁ t with h | h <;> rw [h] <;> assumption) hr
      have hrball : r ∈ ball t₁ δ := by
        rw [mem_ball, Real.dist_eq] at htball ⊢
        rcases le_total t₁ t with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hr
          rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at htball
          linarith [hr.2]
        · rw [min_eq_right hle, max_eq_left hle] at hr
          rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at htball
          linarith [hr.1]
      exact ⟨hrJ, hrball⟩
    set a := min t₁ t
    set b := max t₁ t
    have hab : a < b := by
      rcases lt_or_gt_of_ne hteq with hlt | hlt
      · simpa [a, b, min_eq_right hlt.le, max_eq_left hlt.le] using hlt
      · simpa [a, b, min_eq_left hlt.le, max_eq_right hlt.le] using hlt
    have hIcc_src₁ : ∀ r ∈ Icc a b, (u₁ r).proj ∈ (chartAt H q).source := fun r hr ↦ by
      have ⟨hrJ, hrb⟩ := hsub_J r hr
      exact (hU₁sub ⟨(hU₂sub ⟨hδsub hrb, hrJ⟩).1, hrJ⟩).1
    have hIcc_src₂ : ∀ r ∈ Icc a b, (u₂ r).proj ∈ (chartAt H q).source := fun r hr ↦ by
      have ⟨hrJ, hrb⟩ := hsub_J r hr
      exact (hU₁sub ⟨(hU₂sub ⟨hδsub hrb, hrJ⟩).1, hrJ⟩).2
    have hIcc_mem₁ : ∀ r ∈ Icc a b, z₁ r ∈ closedBall (z₁ t₁) (R / 2) := fun r hr ↦ by
      have ⟨hrJ, hrb⟩ := hsub_J r hr
      exact (hU₂sub ⟨hδsub hrb, hrJ⟩).2.1
    have hIcc_mem₂ : ∀ r ∈ Icc a b, z₂ r ∈ closedBall (z₁ t₁) (R / 2) := fun r hr ↦ by
      have ⟨hrJ, hrb⟩ := hsub_J r hr
      exact (hU₂sub ⟨hδsub hrb, hrJ⟩).2.2
    obtain ⟨hα1, hv1⟩ := (S.isGeodesicVelocityCurveOn_iff_coord (uniqueDiffOn_Icc hab)
      hIcc_src₁).mp (hu₁.mono fun r hr ↦ (hsub_J r hr).1)
    obtain ⟨hα2, hv2⟩ := (S.isGeodesicVelocityCurveOn_iff_coord (uniqueDiffOn_Icc hab)
      hIcc_src₂).mp (hu₂.mono fun r hr ↦ (hsub_J r hr).1)
    have hz1_hd : ∀ r ∈ Icc a b, HasDerivWithinAt z₁ (F (z₁ r)) (Icc a b) r := fun r hr ↦
      (hα1 r hr).prodMk (hv1 r hr)
    have hz2_hd : ∀ r ∈ Icc a b, HasDerivWithinAt z₂ (F (z₂ r)) (Icc a b) r := fun r hr ↦
      (hα2 r hr).prodMk (hv2 r hr)
    have hz1_cont_Icc : ContinuousOn z₁ (Icc a b) := fun r hr ↦ (hz1_hd r hr).continuousWithinAt
    have hz2_cont_Icc : ContinuousOn z₂ (Icc a b) := fun r hr ↦ (hz2_hd r hr).continuousWithinAt
    have hz_eq_t : z₁ t = z₂ t := by
      rcases lt_or_gt_of_ne hteq with hlt | hlt
      · -- `t < t₁`, so `a = t` and `b = t₁`: apply Grönwall to time-reversed curves on `[-t₁, -t]`.
        have ha_eq : a = t := min_eq_right hlt.le
        have hb_eq : b = t₁ := max_eq_left hlt.le
        have hFneg_lip : LipschitzOnWith L (fun p ↦ -F p) (closedBall (z₁ t₁) (R / 2)) :=
          LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
            simpa [dist_neg_neg] using hL.dist_le_mul x hx y hy
        have hhd_rev : ∀ {z : ℝ → E × E},
            (∀ r ∈ Icc a b, HasDerivWithinAt z (F (z r)) (Icc a b) r) →
            ∀ s ∈ Ico (-b) (-a), HasDerivWithinAt (fun r ↦ z (-r)) (-F (z (-s))) (Ici s) s := by
          intro z hz s hs
          have hns : -s ∈ Ioc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
          have h1 := (hz (-s) ⟨hns.1.le, hns.2⟩).scomp s (hasDerivAt_neg s).hasDerivWithinAt
            (show MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) from
              fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
          have h1' : HasDerivWithinAt (fun r ↦ z (-r)) (-F (z (-s))) (Icc (-b) (-a)) s := by
            simpa [Function.comp_def] using h1
          have hnhds : Icc (-b) (-a) ∈ 𝓝[Ici s] s :=
            Filter.mem_of_superset
              (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hs.2)))
              fun r ⟨h1, h2⟩ ↦ ⟨hs.1.trans h1, h2.le⟩
          exact h1'.mono_of_mem_nhdsWithin hnhds
        have hdist := dist_le_of_trajectories_ODE_of_mem (s := fun _ ↦ closedBall (z₁ t₁) (R / 2))
          (v := fun _ p ↦ -F p) (K := L) (δ := 0) (a := -b) (b := -a)
          (fun _ _ ↦ hFneg_lip)
          (hz1_cont_Icc.comp continuous_neg.continuousOn fun r hr ↦
            ⟨by linarith [hr.2], by linarith [hr.1]⟩)
          (hhd_rev hz1_hd) (fun r hr ↦ hIcc_mem₁ (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
          (hz2_cont_Icc.comp continuous_neg.continuousOn fun r hr ↦
            ⟨by linarith [hr.2], by linarith [hr.1]⟩)
          (hhd_rev hz2_hd) (fun r hr ↦ hIcc_mem₂ (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
          (by simp [hb_eq, hz_eq]) (-a) ⟨by linarith, le_rfl⟩
        rw [zero_mul] at hdist
        have h0 : dist (z₁ a) (z₂ a) = 0 := le_antisymm (by simpa using hdist) dist_nonneg
        simpa [ha_eq] using dist_eq_zero.mp h0
      · -- `t₁ < t`, so `a = t₁` and `b = t`: apply Grönwall directly on `[a, b]`.
        have ha_eq : a = t₁ := min_eq_left hlt.le
        have hb_eq : b = t := max_eq_right hlt.le
        have hhd_fwd : ∀ {z : ℝ → E × E},
            (∀ r ∈ Icc a b, HasDerivWithinAt z (F (z r)) (Icc a b) r) →
            ∀ s ∈ Ico a b, HasDerivWithinAt z (F (z s)) (Ici s) s := by
          intro z hz s hs
          have hnhds : Icc a b ∈ 𝓝[Ici s] s :=
            Filter.mem_of_superset
              (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hs.2)))
              fun r ⟨h1, h2⟩ ↦ ⟨hs.1.trans h1, h2.le⟩
          exact (hz s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin hnhds
        have hdist := dist_le_of_trajectories_ODE_of_mem (s := fun _ ↦ closedBall (z₁ t₁) (R / 2))
          (v := fun _ p ↦ F p) (K := L) (δ := 0) (a := a) (b := b)
          (fun _ _ ↦ hL) hz1_cont_Icc (hhd_fwd hz1_hd)
          (fun r hr ↦ hIcc_mem₁ r ⟨hr.1, hr.2.le⟩)
          hz2_cont_Icc (hhd_fwd hz2_hd)
          (fun r hr ↦ hIcc_mem₂ r ⟨hr.1, hr.2.le⟩)
          (by simp [ha_eq, hz_eq]) b ⟨hab.le, le_rfl⟩
        rw [zero_mul] at hdist
        have h0 : dist (z₁ b) (z₂ b) = 0 := le_antisymm hdist dist_nonneg
        simpa [hb_eq] using dist_eq_zero.mp h0
    -- Recover `u₁ t = u₂ t` from `z₁ t = z₂ t` inside the chart `q`.
    have hsrc1t : (u₁ t).proj ∈ (chartAt H q).source :=
      hIcc_src₁ t ⟨min_le_right _ _, le_max_right _ _⟩
    have hsrc2t : (u₂ t).proj ∈ (chartAt H q).source :=
      hIcc_src₂ t ⟨min_le_right _ _, le_max_right _ _⟩
    have hproj_eq : (u₁ t).proj = (u₂ t).proj := by
      have h1 : φ (u₁ t).proj = φ (u₂ t).proj := congrArg Prod.fst hz_eq_t
      have h2 := congrArg φ.symm h1
      rwa [φ.left_inv (by simpa [φ, extChartAt_source] using hsrc1t),
        φ.left_inv (by simpa [φ, extChartAt_source] using hsrc2t)] at h2
    have hv_eq : e.continuousLinearMapAt ℝ (u₁ t).proj (u₁ t).snd =
        e.continuousLinearMapAt ℝ (u₂ t).proj (u₂ t).snd := congrArg Prod.snd hz_eq_t
    have hbase1 : (u₁ t).proj ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc1t
    have hbase2 : (u₂ t).proj ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc2t
    have he1 : e (u₁ t) = e (u₂ t) := by
      apply Prod.ext hproj_eq
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hbase1,
        ← e.continuousLinearMapAt_apply_of_mem ℝ hbase2]
      exact hv_eq
    have hs1 : u₁ t ∈ e.source := by simpa [e.source_eq] using hbase1
    have hs2 : u₂ t ∈ e.source := by simpa [e.source_eq] using hbase2
    exact e.injOn hs1 hs2 he1
  -- `A` is relatively open and relatively closed in preconnected `J`, and contains `t₀`, so `J ⊆
  -- A`.
  intro t ht
  by_contra hne
  have hsub : J ⊆ (⋃ r ∈ A, ball r (hA_open r ‹_›).choose) ∪ (closure A)ᶜ := by
    intro r hr
    by_cases hrA : r ∈ closure A
    · left
      have hr' : r ∈ A := hA_closed r hr hrA
      exact mem_iUnion₂.mpr ⟨r, hr', mem_ball_self (hA_open r hr').choose_spec.1⟩
    · exact Or.inr hrA
  have hopen1 : IsOpen (⋃ r, ⋃ (hr : r ∈ A), ball r (hA_open r hr).choose) :=
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball
  have hne1 : (J ∩ ⋃ r, ⋃ (hr : r ∈ A), ball r (hA_open r hr).choose).Nonempty :=
    ⟨t₀, ht₀, mem_iUnion₂.mpr ⟨t₀, ⟨ht₀, heq⟩, mem_ball_self (hA_open t₀ ⟨ht₀, heq⟩).choose_spec.1⟩⟩
  have hne2 : (J ∩ (closure A)ᶜ).Nonempty :=
    ⟨t, ht, fun hcl ↦ hne (hA_closed t ht hcl).2⟩
  obtain ⟨r, hrJ, hr1, hr2⟩ := hJconn _ _ hopen1 isClosed_closure.isOpen_compl hsub hne1 hne2
  obtain ⟨r₀, hr₀A, hrball⟩ := mem_iUnion₂.mp hr1
  have hrA : r ∈ A := (hA_open r₀ hr₀A).choose_spec.2 ⟨hrJ, hrball⟩
  exact hr2 (subset_closure hrA)

/-- A constant curve with zero tangent vector is a geodesic velocity curve on any `s`. -/
theorem isGeodesicVelocityCurveOn_const [I.Boundaryless] (x : M) (s : Set ℝ) :
    S.IsGeodesicVelocityCurveOn (fun _ ↦ (⟨x, 0⟩ : TangentBundle I M)) s := by
  refine ⟨fun t _ ↦ ?_, fun t _ W _ ↦ ?_⟩
  · have h0 : toSpanSingleton ℝ (0 : TangentSpace I x) = 0 := by ext; simp
    rw [h0]
    exact (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) x t).hasMFDerivWithinAt
  · have hEq : (fun _ : ℝ ↦ S.g x 0 (W x)) = fun _ ↦ 0 := by funext _; simp
    rw [hEq, map_zero, zero_apply]
    exact hasDerivWithinAt_const t s (0 : ℝ)

/-- Helper: continuity of `r ↦ S.g (u r).proj (u r).snd (S.timeOrientation (u r).proj)` along any
geodesic velocity curve `u` on `[a, b]`. -/
private lemma continuousOn_g_timeOrientation [I.Boundaryless]
    {u : ℝ → TangentBundle I M} {a b : ℝ} (hab : a < b)
    (hu : S.IsGeodesicVelocityCurveOn u (Icc a b)) :
    ContinuousOn (fun r ↦ S.g (u r).proj (u r).snd (S.timeOrientation (u r).proj)) (Icc a b) := by
  intro r hr
  set q := (u r).proj
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  have hcont_u : ContinuousWithinAt u (Icc a b) r := hu.continuousOn (uniqueDiffOn_Icc hab) r hr
  have hcont_p : ContinuousWithinAt (fun s ↦ (u s).proj) (Icc a b) r :=
    (hu.hasMFDerivWithinAt_proj r hr).continuousWithinAt
  have hmem : ∀ᶠ s in 𝓝[Icc a b] r, (u s).proj ∈ (chartAt H q).source :=
    hcont_p.preimage_mem_nhdsWithin (chart_source_mem_nhds H q)
  have hα_c : ContinuousWithinAt (fun s ↦ φ (u s).proj) (Icc a b) r :=
    (continuousAt_extChartAt (I := I) q).comp_continuousWithinAt (f := fun s ↦ (u s).proj) hcont_p
  have hs_u : u r ∈ e.source := by
    simpa [e.source_eq] using FiberBundle.mem_baseSet_trivializationAt' q
  have hv_c : ContinuousWithinAt (fun s ↦ (e (u s)).2) (Icc a b) r :=
    (continuous_snd.continuousAt.comp
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hs_u))).comp_continuousWithinAt hcont_u
  have hT_c : ContinuousWithinAt (fun s ↦
    (e ⟨(u s).proj, S.timeOrientation (u s).proj⟩).2) (Icc a b) r := by
    have hT_at : ContinuousAt (fun x ↦ (e ⟨x, S.timeOrientation x⟩).2) q :=
      ((e.contMDiffAt_section_iff (FiberBundle.mem_baseSet_trivializationAt' q)).mp
        (S.timeOrientation_contMDiff q)).continuousAt
    exact hT_at.comp_continuousWithinAt (f := fun s ↦ (u s).proj) hcont_p
  set z₀ : E × E × E := (φ q, (e (u r)).2, (e ⟨q, S.timeOrientation q⟩).2)
  have hg_at : ContinuousAt (fun z : E × E × E ↦ S.metricInCoord q z.1 z.2.1 z.2.2) z₀ := by
    have hM0 : ContDiffAt ℝ ∞ (S.metricInCoord q) z₀.1 :=
      (S.contDiffOn_metricInCoord q).contDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))
    have hM : ContDiffAt ℝ ∞ (fun z : E × E × E ↦ S.metricInCoord q z.1) z₀ :=
      hM0.comp z₀ contDiffAt_fst
    have hsm : ContDiffAt ℝ ∞ (fun z : E × E × E ↦ S.metricInCoord q z.1 z.2.1 z.2.2) z₀ :=
      (hM.clm_apply (contDiffAt_fst.comp z₀ contDiffAt_snd)).clm_apply
        (contDiffAt_snd.comp z₀ contDiffAt_snd)
    exact hsm.continuousAt
  have hcomp : ContinuousWithinAt
      (fun s ↦ S.metricInCoord q (φ (u s).proj) (e (u s)).2
        (e ⟨(u s).proj, S.timeOrientation (u s).proj⟩).2) (Icc a b) r :=
    hg_at.comp_continuousWithinAt
      (f := fun s ↦ (φ (u s).proj, (e (u s)).2, (e ⟨(u s).proj, S.timeOrientation (u s).proj⟩).2))
      (hα_c.prodMk (hv_c.prodMk hT_c))
  have hEq : ∀ᶠ s in 𝓝[Icc a b] r,
      S.g (u s).proj (u s).snd (S.timeOrientation (u s).proj) =
        S.metricInCoord q (φ (u s).proj) (e (u s)).2
          (e ⟨(u s).proj, S.timeOrientation (u s).proj⟩).2 := by
    filter_upwards [hmem] with s hs
    have hbase : (u s).proj ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hs
    have hinv : φ.symm (φ (u s).proj) = (u s).proj :=
      φ.left_inv (by simpa [φ, extChartAt_source] using hs)
    rw [S.metricInCoord_apply, hinv, Trivialization.symmL_apply e hbase,
      Trivialization.symmL_apply e hbase, e.symm_apply_apply_mk hbase (u s).snd,
      e.symm_apply_apply_mk hbase (S.timeOrientation (u s).proj)]
  exact hcomp.congr_of_eventuallyEq hEq (hEq.self_of_nhdsWithin hr)

/-- **Conservation of future-null character along a geodesic:** if `u` is a geodesic velocity
curve on `[a, b]` (`a < b`) and `(u a).snd` is future null, then `(u t).snd` is future null for all
`t ∈ [a, b]`. -/
theorem isFutureNull_of_isGeodesicVelocityCurveOn [T2Space M] [I.Boundaryless]
    {u : ℝ → TangentBundle I M} {a b : ℝ} (hab : a < b)
    (hu : S.IsGeodesicVelocityCurveOn u (Icc a b))
    (ha : S.IsFutureNull (u a).proj (u a).snd) {t : ℝ} (ht : t ∈ Icc a b) :
    S.IsFutureNull (u t).proj (u t).snd := by
  have hg : S.g (u t).proj (u t).snd (u t).snd = 0 :=
    (S.g_const_of_isGeodesicVelocityCurveOn hab hu ht).trans ha.1.2
  have hne_any : ∀ c ∈ Icc a b, (u c).snd ≠ 0 := by
    intro c hc h0
    have hconst := S.isGeodesicVelocityCurveOn_const (u c).proj (Icc a b)
    have heq_c : u c = ⟨(u c).proj, 0⟩ := TotalSpace.ext rfl (heq_of_eq h0)
    have hEq := S.isGeodesicVelocityCurveOn_unique isPreconnected_Icc (uniqueDiffOn_Icc hab)
      hu hconst hc heq_c
    have ha0 : u a = ⟨(u c).proj, 0⟩ := hEq ⟨le_rfl, hab.le⟩
    set e := trivializationAt E (TangentSpace I) (u c).proj
    have he0 : (e (u a)).2 = 0 := by
      rw [ha0]; exact (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' _)).map_zero
    have hproj_a : (u a).proj = (u c).proj := by rw [ha0]
    have hab_base : (u a).proj ∈ e.baseSet := by
      rw [hproj_a]; exact FiberBundle.mem_baseSet_trivializationAt' _
    have hsnd0 : (u a).snd = 0 := by
      have h1 := e.symm_apply_apply_mk hab_base (u a).snd
      rw [he0] at h1
      have hzero : e.symm (u a).proj 0 = 0 := by
        have := (e.symmL ℝ (u a).proj).map_zero
        rwa [Trivialization.symmL_apply e hab_base] at this
      rw [hzero] at h1
      exact h1.symm
    exact ha.1.1 hsnd0
  have hne : (u t).snd ≠ 0 := hne_any t ht
  have hfut : S.g (u t).proj (u t).snd (S.timeOrientation (u t).proj) < 0 := by
    have hf_cont := S.continuousOn_g_timeOrientation hab hu
    by_contra hnot
    push Not at hnot
    have h0mem : (0 : ℝ) ∈ Icc (S.g (u a).proj (u a).snd (S.timeOrientation (u a).proj))
        (S.g (u t).proj (u t).snd (S.timeOrientation (u t).proj)) := ⟨ha.2.le, hnot⟩
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.1 (hf_cont.mono hsub) h0mem
    have hc_mem : c ∈ Icc a b := hsub hc
    have hgc : S.g (u c).proj (u c).snd (u c).snd = 0 :=
      (S.g_const_of_isGeodesicVelocityCurveOn hab hu hc_mem).trans ha.1.2
    have hpos := S.posDef_orthogonal_of_timelike (S.timeOrientation_timelike (u c).proj)
      (by rw [S.symm]; exact hfc) (hne_any c hc_mem)
    linarith
  exact ⟨⟨hne, hg⟩, hfut⟩

/-- **Conservation of future-timelike character along a geodesic.** -/
theorem isFutureTimelike_of_isGeodesicVelocityCurveOn [T2Space M] [I.Boundaryless]
    {u : ℝ → TangentBundle I M} {a b : ℝ} (hab : a < b)
    (hu : S.IsGeodesicVelocityCurveOn u (Icc a b))
    (ha : S.IsFutureTimelike (u a).proj (u a).snd) {t : ℝ} (ht : t ∈ Icc a b) :
    S.IsFutureTimelike (u t).proj (u t).snd := by
  have hg : S.g (u t).proj (u t).snd (u t).snd < 0 :=
    (S.g_const_of_isGeodesicVelocityCurveOn hab hu ht).trans_lt ha.1
  have hfut : S.g (u t).proj (u t).snd (S.timeOrientation (u t).proj) < 0 := by
    have hf_cont := S.continuousOn_g_timeOrientation hab hu
    by_contra hnot
    push Not at hnot
    have h0mem : (0 : ℝ) ∈ Icc (S.g (u a).proj (u a).snd (S.timeOrientation (u a).proj))
        (S.g (u t).proj (u t).snd (S.timeOrientation (u t).proj)) := ⟨ha.2.le, hnot⟩
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.1 (hf_cont.mono hsub) h0mem
    have hc_mem : c ∈ Icc a b := hsub hc
    have hgc : S.g (u c).proj (u c).snd (u c).snd < 0 :=
      (S.g_const_of_isGeodesicVelocityCurveOn hab hu hc_mem).trans_lt ha.1
    have hc_ne : (u c).snd ≠ 0 := by
      intro h0; rw [h0] at hgc; simp only [map_zero] at hgc; exact lt_irrefl 0 hgc
    have hpos := S.posDef_orthogonal_of_timelike (S.timeOrientation_timelike (u c).proj)
      (by rw [S.symm]; exact hfc) hc_ne
    linarith
  exact ⟨hg, hfut⟩

/-- **Affine reparametrization of a geodesic velocity curve.** If `u` is a geodesic velocity curve
on `s` and `c, d : ℝ`, then `t ↦ ⟨(u (c * t + d)).proj, c • (u (c * t + d)).snd⟩` is a geodesic
velocity curve on `(fun t ↦ c * t + d) ⁻¹' s`. -/
theorem isGeodesicVelocityCurveOn_comp_affine [I.Boundaryless]
    {u : ℝ → TangentBundle I M} {s : Set ℝ}
    (hu : S.IsGeodesicVelocityCurveOn u s) (c d : ℝ) :
    S.IsGeodesicVelocityCurveOn
      (fun t ↦ (⟨(u (c * t + d)).proj, c • (u (c * t + d)).snd⟩ : TangentBundle I M))
      ((fun t ↦ c * t + d) ⁻¹' s) := by
  let aff : ℝ → ℝ := fun t ↦ c * t + d
  have haff_d (t : ℝ) : HasDerivAt aff c t := by
    simpa [aff] using ((hasDerivAt_id t).const_mul c).add_const d
  have haff_mf (t : ℝ) : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) aff (aff ⁻¹' s) t
      (toSpanSingleton ℝ c) :=
    (hasMFDerivAt_iff_hasFDerivAt.mpr (haff_d t).hasFDerivAt).hasMFDerivWithinAt
  refine ⟨fun t ht ↦ ?_, fun t ht W hW ↦ ?_⟩
  · have hcomp := (hu.hasMFDerivWithinAt_proj (aff t) ht).comp t (haff_mf t) (mapsTo_preimage aff s)
    refine hcomp.congr_mfderiv ?_
    ext
    change (toSpanSingleton ℝ (u (aff t)).snd) ((toSpanSingleton ℝ c) (1 : ℝ)) =
      (toSpanSingleton ℝ (c • (u (aff t)).snd)) (1 : ℝ)
    simp [toSpanSingleton_apply]
  · have h1 := (hu.hasDerivWithinAt_g (aff t) ht W hW).comp t (haff_d t).hasDerivWithinAt
      (mapsTo_preimage aff s)
    have h2 : HasDerivWithinAt
        (fun r ↦ c * S.g (u (aff r)).proj (u (aff r)).snd (W (u (aff r)).proj))
        (c * (S.g (u (aff t)).proj (u (aff t)).snd
          (S.connection W (u (aff t)).proj (u (aff t)).snd) * c))
        (aff ⁻¹' s) t := h1.const_mul c
    have hEq : EqOn (fun r ↦ S.g (u (aff r)).proj (c • (u (aff r)).snd) (W (u (aff r)).proj))
        (fun r ↦ c * S.g (u (aff r)).proj (u (aff r)).snd (W (u (aff r)).proj)) (aff ⁻¹' s) :=
      fun r _ ↦ by simp [map_smul, smul_eq_mul]
    refine (h2.congr hEq (hEq ht)).congr_deriv ?_
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring

/-! ### Smooth local chart geodesic flow -/

/-- **Smooth local geodesic flow in a chart around any `(x₀, v₀) ∈ φ.target × E`.**
Constructed by multiplying the chart geodesic spray `(x, v) ↦ (v, -Γ_q(x)(v, v))` by a smooth
compactly supported bump function, solving the globally Lipschitz ODE on all of `ℝ × (E × E)`,
and invoking `ODE.contDiffOn_solutions`. -/
theorem exists_chartGeodesicFlow [T2Space M] [I.Boundaryless] (q : M)
    {x₀ v₀ : E} (hx₀ : x₀ ∈ (extChartAt I q).target) :
    ∃ (ε r δ : ℝ) (Φ : ℝ → E × E → E × E),
      0 < ε ∧ 0 < r ∧ 0 < δ ∧
      ball x₀ r ⊆ (extChartAt I q).target ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E × E ↦ Φ p.1 p.2)
        (Ioo (-ε) ε ×ˢ (ball x₀ r ×ˢ ball v₀ δ)) ∧
      (∀ z ∈ ball x₀ r ×ˢ ball v₀ δ, Φ 0 z = z) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ z ∈ ball x₀ r ×ˢ ball v₀ δ,
        (Φ t z).1 ∈ (extChartAt I q).target ∧
        HasDerivAt (fun s ↦ Φ s z) ((Φ t z).2, -S.christoffel q (Φ t z).1 (Φ t z).2 (Φ t z).2) t) :=
          by
  have : CompleteSpace (E × E) := FiniteDimensional.completeSpace ℝ (E × E)
  set φ := extChartAt I q
  set p₀ : E × E := (x₀, v₀)
  have hopen_tgt : IsOpen φ.target := isOpen_extChartAt_target q
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hopen_tgt x₀ hx₀
  -- Define a smooth bump `ψ` on `E × E` centered at `p₀` with `rIn = R/4`, `rOut = R/2`.
  -- Notice `ball p₀ (R/2) ⊆ ball x₀ (R/2) ×ˢ ball v₀ (R/2) ⊆ φ.target ×ˢ univ`.
  let ψ : ContDiffBump p₀ := ⟨R / 4, R / 2, by linarith, by linarith⟩
  let F : E × E → E × E := fun p ↦ (p.2, -S.christoffel q p.1 p.2 p.2)
  let Fcut : E × E → E × E := fun p ↦ ψ p • F p
  have hF_sm : ContDiffOn ℝ ∞ F (φ.target ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.2) (φ.target ×ˢ univ) := contDiffOn_snd
    have hΓ : ContDiffOn ℝ ∞ (fun p : E × E ↦ S.christoffel q p.1) (φ.target ×ˢ univ) :=
      (S.contDiffOn_christoffel q).comp contDiffOn_fst (fun p hp ↦ hp.1)
    exact h1.prodMk (((hΓ.clm_apply h1).clm_apply h1).neg)
  have hball_sub : closedBall p₀ (R / 2) ⊆ φ.target ×ˢ (univ : Set E) := by
    intro p hp
    refine ⟨hRsub ?_, mem_univ _⟩
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖p.1 - x₀‖ ≤ ‖p - p₀‖ := norm_fst_le (p - p₀)
    have h2 : ‖p - p₀‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hp
    linarith
  have hFcut_sm : ContDiff ℝ ∞ Fcut := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ closedBall p₀ (R / 2)
    · have hopen_prod : IsOpen (φ.target ×ˢ (univ : Set E)) := hopen_tgt.prod isOpen_univ
      exact (ψ.contDiffAt (n := (⊤ : ℕ∞))).smul
        (hF_sm.contDiffAt (hopen_prod.mem_nhds (hball_sub hp)))
    · have h0 : Fcut =ᶠ[𝓝 p] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] with y hy
        have hny : y ∉ ball p₀ (R / 2) := fun h ↦ hy (ball_subset_closedBall h)
        have hψ0 : ψ y = 0 := by
          by_contra hne
          exact hny (by simpa [ψ, ψ.support_eq] using Function.mem_support.mpr hne)
        simp [Fcut, hψ0]
      exact (contDiffAt_const (c := (0 : E × E))).congr_of_eventuallyEq h0
  have hFcut_lip : ∃ L : NNReal, LipschitzWith L Fcut := by
    have hDF_cont : Continuous (fderiv ℝ Fcut) := hFcut_sm.continuous_fderiv (by simp)
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall p₀ (R / 2)).exists_bound_of_continuousOn hDF_cont.continuousOn
    refine ⟨⟨max C 0, le_max_right _ _⟩,
      lipschitzWith_of_nnNorm_fderiv_le (hFcut_sm.differentiable (by simp)) fun p ↦ ?_⟩
    change (‖fderiv ℝ Fcut p‖₊ : ℝ) ≤ max C 0
    rw [coe_nnNorm]
    by_cases hp : p ∈ closedBall p₀ (R / 2)
    · exact (hC p hp).trans (le_max_left _ _)
    · have h0 : Fcut =ᶠ[𝓝 p] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] with y hy
        have hny : y ∉ ball p₀ (R / 2) := fun h ↦ hy (ball_subset_closedBall h)
        have hψ0 : ψ y = 0 := by
          by_contra hne
          exact hny (by simpa [ψ, ψ.support_eq] using Function.mem_support.mpr hne)
        simp [Fcut, hψ0]
      have hfd0 : fderiv ℝ Fcut p = 0 := by
        rw [h0.fderiv_eq]; exact fderiv_const_apply (0 : E × E)
      rw [hfd0, norm_zero]
      exact le_max_right _ _
  obtain ⟨L, hL⟩ := hFcut_lip
  have hsol : ∀ z : E × E, ∃! γ : ℝ → E × E, γ 0 = z ∧ ∀ t, HasDerivAt γ (Fcut (γ t)) t :=
    fun z ↦ MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ ↦ Fcut) 0 z L (hFcut_sm.continuous.comp continuous_snd) (fun _ ↦ hL)
  let Φ : ℝ → E × E → E × E := fun t z ↦ (hsol z).choose t
  have hΦ0 : ∀ z, Φ 0 z = z := fun z ↦ (hsol z).choose_spec.1.1
  have hΦd : ∀ z t, HasDerivAt (fun s ↦ Φ s z) (Fcut (Φ t z)) t :=
    fun z t ↦ (hsol z).choose_spec.1.2 t
  have hΦ_sm : ContDiffOn ℝ ∞ (fun p : ℝ × E × E ↦ Φ p.1 p.2) (univ ×ˢ univ) := by
    have h1 := ODE.contDiffOn_solutions (θ := fun p : ℝ × E × E ↦ Φ p.1 p.2) (n := (⊤ : ℕ∞))
      (by simp) isOpen_univ isOpen_univ isOpen_univ ordConnected_univ
      (hFcut_sm.of_le (by exact_mod_cast le_top)).contDiffOn
      (mapsTo_univ _ _) (fun z _ ↦ hΦ0 z)
      (fun z _ t _ ↦ (hΦd z t).hasDerivWithinAt) (mem_univ 0)
    exact h1
  have hΦ_cont : Continuous (fun p : ℝ × E × E ↦ Φ p.1 p.2) := by
    have := hΦ_sm.continuousOn
    rwa [univ_prod_univ, continuousOn_univ] at this
  have hpre : (fun p : ℝ × E × E ↦ Φ p.1 p.2) ⁻¹' ball p₀ (R / 4) ∈ 𝓝 ((0 : ℝ), p₀) :=
    hΦ_cont.continuousAt.preimage_mem_nhds (by rw [hΦ0]; exact ball_mem_nhds p₀ (by linarith))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨U_t, hUt, U_z, hUz, hUsub⟩ := hpre
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hUt
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hUz
  obtain ⟨U_x, hUx, U_v, hUv, hUzsub⟩ := hUz
  obtain ⟨r', hr', hr'sub⟩ := Metric.mem_nhds_iff.mp hUx
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hUv
  set r := min r' (R / 2)
  have hr : 0 < r := lt_min hr' (by linarith)
  refine ⟨ε, r, δ, Φ, hε, hr, hδ,
    (ball_subset_ball (min_le_right _ _)).trans
      (ball_subset_ball (half_lt_self hR).le |>.trans hRsub),
    hΦ_sm.mono (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩), fun z _ ↦ hΦ0 z, fun t ht z hz ↦ ?_⟩
  have ht_ball : t ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht
  have hmem_in : Φ t z ∈ ball p₀ (R / 4) :=
    hUsub (Set.mk_mem_prod (hεsub ht_ball)
      (hUzsub (Set.mk_mem_prod (hr'sub (ball_subset_ball (min_le_left _ _) hz.1)) (hδsub hz.2))))
  have hψ1 : ψ (Φ t z) = 1 :=
    ψ.one_of_mem_closedBall (ball_subset_closedBall hmem_in)
  have hFcut_eq : Fcut (Φ t z) = F (Φ t z) := by simp [Fcut, hψ1]
  refine ⟨(hball_sub (ball_subset_closedBall (ball_subset_ball (by linarith : R / 4 ≤
    R / 2) hmem_in))).1,
    ?_⟩
  change HasDerivAt (fun s ↦ Φ s z) (F (Φ t z)) t
  rw [← hFcut_eq]
  exact hΦd z t

/-- **Local chart geodesic flow around zero velocity `(φ q, 0)` on `(-2, 2)`.**
Because `Φ (t, (x, 0)) = (x, 0)` for all `t ∈ ℝ`, compactness of `[-2, 2]` yields `r, δ > 0`
such that the `C^∞` chart geodesic flow exists on `(-2, 2) ×ˢ (ball (φ q) r ×ˢ ball 0 δ)`,
fixes `t = 0`, stays in `(extChartAt I q).target`, and satisfies the second-order geodesic ODE. -/
theorem exists_chartGeodesicFlow_zero [T2Space M] [I.Boundaryless] (q : M) :
    ∃ (r δ : ℝ) (Φ : ℝ → E × E → E × E),
      0 < r ∧ 0 < δ ∧
      ball (extChartAt I q q) r ⊆ (extChartAt I q).target ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E × E ↦ Φ p.1 p.2)
        (Ioo (-2) 2 ×ˢ (ball (extChartAt I q q) r ×ˢ ball (0 : E) δ)) ∧
      (∀ z ∈ ball (extChartAt I q q) r ×ˢ ball (0 : E) δ, Φ 0 z = z) ∧
      (∀ t ∈ Ioo (-2) 2, ∀ z ∈ ball (extChartAt I q q) r ×ˢ ball (0 : E) δ,
        (Φ t z).1 ∈ (extChartAt I q).target ∧
        HasDerivAt (fun s ↦ Φ s z) ((Φ t z).2, -S.christoffel q (Φ t z).1 (Φ t z).2 (Φ t z).2) t) :=
          by
  have : CompleteSpace (E × E) := FiniteDimensional.completeSpace ℝ (E × E)
  set φ := extChartAt I q
  set x₀ := φ q
  set p₀ : E × E := (x₀, 0)
  have hopen_tgt : IsOpen φ.target := isOpen_extChartAt_target q
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hopen_tgt x₀ (mem_extChartAt_target q)
  let ψ : ContDiffBump p₀ := ⟨R / 4, R / 2, by linarith, by linarith⟩
  let F : E × E → E × E := fun p ↦ (p.2, -S.christoffel q p.1 p.2 p.2)
  let Fcut : E × E → E × E := fun p ↦ ψ p • F p
  have hF_sm : ContDiffOn ℝ ∞ F (φ.target ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.2) (φ.target ×ˢ univ) := contDiffOn_snd
    have hΓ : ContDiffOn ℝ ∞ (fun p : E × E ↦ S.christoffel q p.1) (φ.target ×ˢ univ) :=
      (S.contDiffOn_christoffel q).comp contDiffOn_fst (fun p hp ↦ hp.1)
    exact h1.prodMk (((hΓ.clm_apply h1).clm_apply h1).neg)
  have hball_sub : closedBall p₀ (R / 2) ⊆ φ.target ×ˢ (univ : Set E) := by
    intro p hp
    refine ⟨hRsub ?_, mem_univ _⟩
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖p.1 - x₀‖ ≤ ‖p - p₀‖ := norm_fst_le (p - p₀)
    have h2 : ‖p - p₀‖ ≤ R / 2 := by simpa [mem_closedBall, dist_eq_norm] using hp
    linarith
  have hFcut_sm : ContDiff ℝ ∞ Fcut := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ closedBall p₀ (R / 2)
    · exact (ψ.contDiffAt (n := (⊤ : ℕ∞))).smul
        (hF_sm.contDiffAt ((hopen_tgt.prod isOpen_univ).mem_nhds (hball_sub hp)))
    · have h0 : Fcut =ᶠ[𝓝 p] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] with y hy
        have hny : y ∉ ball p₀ (R / 2) := fun h ↦ hy (ball_subset_closedBall h)
        have hψ0 : ψ y = 0 := by
          by_contra hne
          exact hny (by simpa [ψ, ψ.support_eq] using Function.mem_support.mpr hne)
        simp [Fcut, hψ0]
      exact (contDiffAt_const (c := (0 : E × E))).congr_of_eventuallyEq h0
  have hFcut_lip : ∃ L : NNReal, LipschitzWith L Fcut := by
    have hDF_cont : Continuous (fderiv ℝ Fcut) := hFcut_sm.continuous_fderiv (by simp)
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall p₀ (R / 2)).exists_bound_of_continuousOn hDF_cont.continuousOn
    refine ⟨⟨max C 0, le_max_right _ _⟩,
      lipschitzWith_of_nnNorm_fderiv_le (hFcut_sm.differentiable (by simp)) fun p ↦ ?_⟩
    change (‖fderiv ℝ Fcut p‖₊ : ℝ) ≤ max C 0
    rw [coe_nnNorm]
    by_cases hp : p ∈ closedBall p₀ (R / 2)
    · exact (hC p hp).trans (le_max_left _ _)
    · have h0 : Fcut =ᶠ[𝓝 p] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hp] with y hy
        have hny : y ∉ ball p₀ (R / 2) := fun h ↦ hy (ball_subset_closedBall h)
        have hψ0 : ψ y = 0 := by
          by_contra hne
          exact hny (by simpa [ψ, ψ.support_eq] using Function.mem_support.mpr hne)
        simp [Fcut, hψ0]
      have hfd0 : fderiv ℝ Fcut p = 0 := by
        rw [h0.fderiv_eq]; exact fderiv_const_apply (0 : E × E)
      rw [hfd0, norm_zero]
      exact le_max_right _ _
  obtain ⟨L, hL⟩ := hFcut_lip
  have hsol : ∀ z : E × E, ∃! γ : ℝ → E × E, γ 0 = z ∧ ∀ t, HasDerivAt γ (Fcut (γ t)) t :=
    fun z ↦ MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ ↦ Fcut) 0 z L (hFcut_sm.continuous.comp continuous_snd) (fun _ ↦ hL)
  let Φ : ℝ → E × E → E × E := fun t z ↦ (hsol z).choose t
  have hΦ0 : ∀ z, Φ 0 z = z := fun z ↦ (hsol z).choose_spec.1.1
  have hΦd : ∀ z t, HasDerivAt (fun s ↦ Φ s z) (Fcut (Φ t z)) t :=
    fun z t ↦ (hsol z).choose_spec.1.2 t
  have hΦ_sm : ContDiffOn ℝ ∞ (fun p : ℝ × E × E ↦ Φ p.1 p.2) (univ ×ˢ univ) :=
    ODE.contDiffOn_solutions (θ := fun p : ℝ × E × E ↦ Φ p.1 p.2) (n := (⊤ : ℕ∞)) (by simp)
      isOpen_univ isOpen_univ isOpen_univ ordConnected_univ
      (hFcut_sm.of_le (by exact_mod_cast le_top)).contDiffOn
      (mapsTo_univ _ _) (fun z _ ↦ hΦ0 z)
      (fun z _ t _ ↦ (hΦd z t).hasDerivWithinAt) (mem_univ 0)
  have hΦ_cont : Continuous (fun p : ℝ × E × E ↦ Φ p.1 p.2) := by
    have := hΦ_sm.continuousOn
    rwa [univ_prod_univ, continuousOn_univ] at this
  have hΦ_p0 : ∀ t : ℝ, Φ t p₀ = p₀ := by
    have hconst : (fun _ : ℝ ↦ p₀) = (hsol p₀).choose :=
      (hsol p₀).choose_spec.2 (fun _ ↦ p₀) ⟨rfl, fun t ↦ by
        have hF0 : Fcut p₀ = 0 := by simp [Fcut, F, p₀]
        rw [hF0]; exact hasDerivAt_const t p₀⟩
    intro t; exact (congrFun hconst t).symm
  have htube : ∀ t ∈ Icc (-2 : ℝ) 2, (t, p₀) ∈ (fun p : ℝ × E × E ↦
    Φ p.1 p.2) ⁻¹' ball p₀ (R / 4) :=
    fun t _ ↦ by simp [hΦ_p0 t, mem_ball_self (by linarith : 0 < R / 4)]
  have hopen_pre : IsOpen ((fun p : ℝ × E × E ↦ Φ p.1 p.2) ⁻¹' ball p₀ (R / 4)) :=
    isOpen_ball.preimage hΦ_cont
  obtain ⟨U_t, U_z, _, hUz_open, hIcc_sub, hp₀_mem, hprod_sub⟩ :=
    generalized_tube_lemma (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) (isCompact_singleton (x := p₀))
      hopen_pre (fun ⟨pt, pz⟩ ⟨ht, hp2⟩ ↦ by
        have hpz : pz = p₀ := mem_singleton_iff.mp hp2
        change Φ pt pz ∈ ball p₀ (R / 4)
        rw [hpz]
        exact htube pt ht)
  have hp₀_Uz : p₀ ∈ U_z := hp₀_mem (mem_singleton p₀)
  have hUz_nhds : U_z ∈ 𝓝 p₀ := hUz_open.mem_nhds hp₀_Uz
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hUz_nhds
  obtain ⟨U_x, hUx, U_v, hUv, hUzsub⟩ := hUz_nhds
  obtain ⟨r', hr', hr'sub⟩ := Metric.mem_nhds_iff.mp hUx
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hUv
  set r := min r' (R / 2)
  have hr : 0 < r := lt_min hr' (by linarith)
  refine ⟨r, δ, Φ, hr, hδ,
    (ball_subset_ball (min_le_right _ _)).trans
      ((ball_subset_ball (half_lt_self hR).le).trans hRsub),
    hΦ_sm.mono (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩), fun z _ ↦ hΦ0 z, fun t ht z hz ↦ ?_⟩
  have hmem_in : Φ t z ∈ ball p₀ (R / 4) :=
    hprod_sub (Set.mk_mem_prod (hIcc_sub ⟨ht.1.le, ht.2.le⟩)
      (hUzsub (Set.mk_mem_prod (hr'sub (ball_subset_ball (min_le_left _ _) hz.1)) (hδsub hz.2))))
  have hψ1 : ψ (Φ t z) = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall hmem_in)
  have hFcut_eq : Fcut (Φ t z) = F (Φ t z) := by simp [Fcut, hψ1]
  refine ⟨(hball_sub (ball_subset_closedBall (ball_subset_ball (by linarith : R / 4 ≤
    R / 2) hmem_in))).1,
    ?_⟩
  change HasDerivAt (fun s ↦ Φ s z) (F (Φ t z)) t
  rw [← hFcut_eq]
  exact hΦd z t

/-! ### Global maximal geodesic flow and openness/continuity of the geodesic domain -/

/-- The maximal open interval `S.geoDomain p ⊆ ℝ` containing `0` on which the geodesic with
initial velocity `p : TangentBundle I M` is defined. -/
def geoDomain (p : TangentBundle I M) : Set ℝ :=
  ⋃ (J : Set ℝ) (_ : IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧
      ∃ u : ℝ → TangentBundle I M, u 0 = p ∧ S.IsGeodesicVelocityCurveOn u J), J

/-- Local existence of a geodesic velocity curve on an open interval around `0` with any
prescribed initial tangent vector `p : TangentBundle I M`. -/
theorem exists_local_geodesic [T2Space M] [I.Boundaryless] (p : TangentBundle I M) :
    ∃ (ε : ℝ) (u : ℝ → TangentBundle I M),
      0 < ε ∧ u 0 = p ∧ S.IsGeodesicVelocityCurveOn u (Ioo (-ε) ε) := by
  obtain ⟨q, pv⟩ := p
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  set v₀ : E := e.continuousLinearMapAt ℝ q pv
  obtain ⟨ε, r, δ, Φ, hε, hr, hδ, _, _, hΦ0, hΦode⟩ :=
    S.exists_chartGeodesicFlow q (v₀ := v₀) (mem_extChartAt_target q)
  have hz0 : (φ q, v₀) ∈ ball (φ q) r ×ˢ ball v₀ δ := ⟨mem_ball_self hr, mem_ball_self hδ⟩
  let u : ℝ → TangentBundle I M := fun t ↦
    ⟨φ.symm (Φ t (φ q, v₀)).1, e.symmL ℝ (φ.symm (Φ t (φ q, v₀)).1) (Φ t (φ q, v₀)).2⟩
  have hu0 : u 0 = ⟨q, pv⟩ := by
    have hqbase : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
    have h1 : (u 0).proj = q := by
      change φ.symm (Φ 0 (φ q, v₀)).1 = q
      rw [hΦ0 _ hz0]; exact extChartAt_to_inv q
    have hs1 : u 0 ∈ e.source := by
      rw [e.source_eq]; change (u 0).proj ∈ e.baseSet; rw [h1]; exact hqbase
    have hs2 : (⟨q, pv⟩ : TangentBundle I M) ∈ e.source := by simpa [e.source_eq] using hqbase
    apply e.injOn hs1 hs2
    change e (u 0) = e ⟨q, pv⟩
    rw [← e.mk_proj_snd hs1, ← e.mk_proj_snd hs2]
    refine Prod.ext h1 ?_
    change (e ⟨φ.symm (Φ 0 (φ q, v₀)).1,
      e.symmL ℝ (φ.symm (Φ 0 (φ q, v₀)).1) (Φ 0 (φ q, v₀)).2⟩).2 =
      (e ⟨q, pv⟩).2
    have hbase0 : φ.symm (Φ 0 (φ q, v₀)).1 ∈ e.baseSet := by
      change (u 0).proj ∈ e.baseSet; rw [h1]; exact hqbase
    rw [Trivialization.symmL_apply e hbase0, e.apply_mk_symm hbase0, hΦ0 _ hz0]
    exact e.continuousLinearMapAt_apply_of_mem ℝ hqbase pv
  refine ⟨ε, u, hε, hu0, ?_⟩
  have hsrc : ∀ t ∈ Ioo (-ε) ε, (u t).proj ∈ (chartAt H q).source := fun t ht ↦ by
    simpa [u, φ, extChartAt_source] using φ.map_target (hΦode t ht _ hz0).1
  rw [S.isGeodesicVelocityCurveOn_iff_coord isOpen_Ioo.uniqueDiffOn hsrc]
  have hα_eq : ∀ t ∈ Ioo (-ε) ε, φ (u t).proj = (Φ t (φ q, v₀)).1 := fun t ht ↦
    φ.right_inv (hΦode t ht _ hz0).1
  have hv_eq : ∀ t ∈ Ioo (-ε) ε, e.continuousLinearMapAt ℝ (u t).proj (u t).snd =
      (Φ t (φ q, v₀)).2 := fun t ht ↦ by
    have hbase : (u t).proj ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc t ht
    dsimp [u, e] at hbase ⊢
    rw [Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) q) hbase,
      (trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem ℝ hbase,
      (trivializationAt E (TangentSpace I) q).apply_mk_symm hbase]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t
      (hΦode t ht _ hz0).2).hasDerivWithinAt (s := Ioo (-ε) ε)
    exact (h1.congr (fun s hs ↦ hα_eq s hs) (hα_eq t ht)).congr_deriv (hv_eq t ht).symm
  · have h1 := ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t
      (hΦode t ht _ hz0).2).hasDerivWithinAt (s := Ioo (-ε) ε)
    refine (h1.congr (fun s hs ↦ hv_eq s hs) (hv_eq t ht)).congr_deriv ?_
    change -S.christoffel q (Φ t (φ q, v₀)).1 (Φ t (φ q, v₀)).2 (Φ t (φ q, v₀)).2 =
      -S.christoffel q (φ (u t).proj) (e.continuousLinearMapAt ℝ (u t).proj (u t).snd)
        (e.continuousLinearMapAt ℝ (u t).proj (u t).snd)
    rw [hα_eq t ht, hv_eq t ht]

theorem zero_mem_geoDomain [T2Space M] [I.Boundaryless] (p : TangentBundle I M) :
    (0 : ℝ) ∈ S.geoDomain p := by
  obtain ⟨ε, u, hε, hu0, hu⟩ := S.exists_local_geodesic p
  exact mem_iUnion₂.mpr ⟨Ioo (-ε) ε, ⟨isOpen_Ioo, ordConnected_Ioo, ⟨by linarith, hε⟩, u, hu0, hu⟩,
    ⟨by linarith, hε⟩⟩

theorem isOpen_geoDomain (p : TangentBundle I M) : IsOpen (S.geoDomain p) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun h ↦ h.1

theorem ordConnected_geoDomain [T2Space M] [I.Boundaryless] (p : TangentBundle I M) :
    (S.geoDomain p).OrdConnected := by
  constructor
  intro a ha b hb c hc
  obtain ⟨Ja, ⟨hJa_open, hJa_ord, h0a, ua, _, _⟩, haJ⟩ := mem_iUnion₂.mp ha
  obtain ⟨Jb, ⟨hJb_open, hJb_ord, h0b, ub, _, _⟩, hbJ⟩ := mem_iUnion₂.mp hb
  rcases le_total c 0 with hc0 | hc0
  · exact mem_iUnion₂.mpr ⟨Ja, ⟨hJa_open, hJa_ord, h0a, ua, ‹_›, ‹_›⟩,
      hJa_ord.out haJ h0a ⟨hc.1, hc0⟩⟩
  · exact mem_iUnion₂.mpr ⟨Jb, ⟨hJb_open, hJb_ord, h0b, ub, ‹_›, ‹_›⟩,
      hJb_ord.out h0b hbJ ⟨hc0, hc.2⟩⟩

open Classical in
/-- The maximal geodesic velocity curve `S.maxGeo p : ℝ → TangentBundle I M` starting at `p`.
For `t ∈ S.geoDomain p`, it evaluates the unique geodesic velocity curve through `p` at `t`. -/
def maxGeo (p : TangentBundle I M) (t : ℝ) : TangentBundle I M :=
  if h : t ∈ S.geoDomain p then
    ((mem_iUnion₂.mp h).choose_spec.1.2.2.2).choose t
  else p

/-- Any geodesic velocity curve on an open interval `J` with `0 ∈ J` and `u 0 = p` agrees with
`S.maxGeo p` on `J`. -/
theorem maxGeo_eq_of_isGeodesicVelocityCurveOn_open [T2Space M] [I.Boundaryless]
    {p : TangentBundle I M} {u : ℝ → TangentBundle I M} {J : Set ℝ}
    (hJopen : IsOpen J) (hJord : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hu0 : u 0 = p) (hu : S.IsGeodesicVelocityCurveOn u J) :
    J ⊆ S.geoDomain p ∧ EqOn (S.maxGeo p) u J := by
  have hsub : J ⊆ S.geoDomain p := fun t ht ↦
    mem_iUnion₂.mpr ⟨J, ⟨hJopen, hJord, h0, u, hu0, hu⟩, ht⟩
  refine ⟨hsub, fun t ht ↦ ?_⟩
  have htm : t ∈ S.geoDomain p := hsub ht
  simp only [maxGeo, htm, ↓reduceDIte]
  set J' := (mem_iUnion₂.mp htm).choose
  have hJ' := (mem_iUnion₂.mp htm).choose_spec
  set u' := hJ'.1.2.2.2.choose
  have hu' := hJ'.1.2.2.2.choose_spec
  have hcap_open : IsOpen (J' ∩ J) := hJ'.1.1.inter hJopen
  have hcap_ord : (J' ∩ J).OrdConnected := hJ'.1.2.1.inter hJord
  have hcap_conn : IsPreconnected (J' ∩ J) := hcap_ord.isPreconnected
  have hEq := S.isGeodesicVelocityCurveOn_unique hcap_conn hcap_open.uniqueDiffOn
    (hu'.2.mono inter_subset_left) (hu.mono inter_subset_right)
    ⟨hJ'.1.2.2.1, h0⟩ (hu'.1.trans hu0.symm)
  exact hEq ⟨hJ'.2, ht⟩

theorem maxGeo_zero [T2Space M] [I.Boundaryless] (p : TangentBundle I M) :
    S.maxGeo p 0 = p := by
  obtain ⟨ε, u, hε, hu0, hu⟩ := S.exists_local_geodesic p
  have ⟨_, hEq⟩ := S.maxGeo_eq_of_isGeodesicVelocityCurveOn_open isOpen_Ioo ordConnected_Ioo
    ⟨by linarith, hε⟩ hu0 hu
  exact (hEq ⟨by linarith, hε⟩).trans hu0

theorem isGeodesicVelocityCurveOn_maxGeo [T2Space M] [I.Boundaryless] (p : TangentBundle I M) :
    S.IsGeodesicVelocityCurveOn (S.maxGeo p) (S.geoDomain p) := by
  refine ⟨fun t ht ↦ ?_, fun t ht W hW ↦ ?_⟩
  · obtain ⟨J, ⟨hJopen, hJord, h0, u, hu0, hu⟩, htJ⟩ := mem_iUnion₂.mp ht
    have ⟨_, hEq⟩ := S.maxGeo_eq_of_isGeodesicVelocityCurveOn_open hJopen hJord h0 hu0 hu
    have h1 := (hu.hasMFDerivWithinAt_proj t htJ).hasMFDerivAt (hJopen.mem_nhds htJ)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r ↦ (S.maxGeo p r).proj) t
        (toSpanSingleton ℝ (S.maxGeo p t).snd) := by
      rw [hEq htJ]
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hJopen.mem_nhds htJ) fun r hr ↦
        congrArg TotalSpace.proj (hEq hr))
    exact h2.hasMFDerivWithinAt
  · obtain ⟨J, ⟨hJopen, hJord, h0, u, hu0, hu⟩, htJ⟩ := mem_iUnion₂.mp ht
    have ⟨_, hEq⟩ := S.maxGeo_eq_of_isGeodesicVelocityCurveOn_open hJopen hJord h0 hu0 hu
    have hWu : MDiffAt (T% W) (u t).proj := by rwa [← hEq htJ]
    have h1 := (hu.hasDerivWithinAt_g t htJ W hWu).hasDerivAt (hJopen.mem_nhds htJ)
    have h2 : HasDerivAt (fun r ↦
      S.g (S.maxGeo p r).proj (S.maxGeo p r).snd (W (S.maxGeo p r).proj))
        (S.g (S.maxGeo p t).proj (S.maxGeo p t).snd
          (S.connection W (S.maxGeo p t).proj (S.maxGeo p t).snd)) t := by
      rw [hEq htJ]
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hJopen.mem_nhds htJ) fun r hr ↦
        by dsimp only; rw [hEq hr])
    exact h2.hasDerivWithinAt

/-- **Geodesic flow law:** if `s ∈ S.geoDomain p` and `t ∈ S.geoDomain (S.maxGeo p s)`, then
`s + t ∈ S.geoDomain p` and `S.maxGeo p (s + t) = S.maxGeo (S.maxGeo p s) t`. -/
theorem maxGeo_add [T2Space M] [I.Boundaryless] {p : TangentBundle I M} {s t : ℝ}
    (hs : s ∈ S.geoDomain p) (ht : t ∈ S.geoDomain (S.maxGeo p s)) :
    s + t ∈ S.geoDomain p ∧ S.maxGeo p (s + t) = S.maxGeo (S.maxGeo p s) t := by
  set q := S.maxGeo p s
  set J₁ := S.geoDomain p
  set J₂ := (fun r ↦ r - s) ⁻¹' S.geoDomain q
  have hJ₁open : IsOpen J₁ := S.isOpen_geoDomain p
  have hJ₂open : IsOpen J₂ := (S.isOpen_geoDomain q).preimage (continuous_id.sub continuous_const)
  have hsJ₂ : s ∈ J₂ := by simpa [J₂] using S.zero_mem_geoDomain q
  have hcap_ord : (J₁ ∩ J₂).OrdConnected :=
    (S.ordConnected_geoDomain p).inter (by
      constructor; intro a ha b hb c hc
      exact (S.ordConnected_geoDomain q).out ha hb ⟨by linarith [hc.1], by linarith [hc.2]⟩)
  have hshift_geo : S.IsGeodesicVelocityCurveOn (fun r ↦ S.maxGeo q (r - s)) J₂ := by
    have h1 := S.isGeodesicVelocityCurveOn_comp_affine (S.isGeodesicVelocityCurveOn_maxGeo q) 1 (-s)
    convert h1 using 1
    · funext r; rw [one_mul, ← sub_eq_add_neg, one_smul]
    · ext r; simp [J₂, sub_eq_add_neg]
  have hEq_cap : EqOn (S.maxGeo p) (fun r ↦ S.maxGeo q (r - s)) (J₁ ∩ J₂) :=
    S.isGeodesicVelocityCurveOn_unique hcap_ord.isPreconnected (hJ₁open.inter hJ₂open).uniqueDiffOn
      ((S.isGeodesicVelocityCurveOn_maxGeo p).mono inter_subset_left)
      (hshift_geo.mono inter_subset_right) ⟨hs, hsJ₂⟩ (by simp [q, S.maxGeo_zero])
  classical
  let w : ℝ → TangentBundle I M := fun r ↦ if r ∈ J₁ then S.maxGeo p r else S.maxGeo q (r - s)
  have hw_J₁ : EqOn w (S.maxGeo p) J₁ := fun r hr ↦ by simp [w, hr]
  have hw_J₂ : EqOn w (fun r ↦ S.maxGeo q (r - s)) J₂ := fun r hr ↦ by
    by_cases hr₁ : r ∈ J₁
    · simp only [w, hr₁, ↓reduceIte]; exact hEq_cap ⟨hr₁, hr⟩
    · simp [w, hr₁]
  have hw_geo : S.IsGeodesicVelocityCurveOn w (J₁ ∪ J₂) := by
    refine ⟨fun r hr ↦ ?_, fun r hr W hW ↦ ?_⟩
    · rcases hr with hr₁ | hr₂
      · have h1 :=
          ((S.isGeodesicVelocityCurveOn_maxGeo p).hasMFDerivWithinAt_proj r hr₁).hasMFDerivAt
          (hJ₁open.mem_nhds hr₁)
        have hEq : (fun x ↦ (w x).proj) =ᶠ[𝓝 r] fun x ↦ (S.maxGeo p x).proj :=
          Filter.eventually_of_mem (hJ₁open.mem_nhds hr₁) fun x hx ↦
            congrArg TotalSpace.proj (hw_J₁ hx)
        rw [hw_J₁ hr₁]
        exact (h1.congr_of_eventuallyEq hEq).hasMFDerivWithinAt
      · have h1 := (hshift_geo.hasMFDerivWithinAt_proj r hr₂).hasMFDerivAt (hJ₂open.mem_nhds hr₂)
        have hEq : (fun x ↦ (w x).proj) =ᶠ[𝓝 r] fun x ↦ (S.maxGeo q (x - s)).proj :=
          Filter.eventually_of_mem (hJ₂open.mem_nhds hr₂) fun x hx ↦
            congrArg TotalSpace.proj (hw_J₂ hx)
        rw [hw_J₂ hr₂]
        exact (h1.congr_of_eventuallyEq hEq).hasMFDerivWithinAt
    · rcases hr with hr₁ | hr₂
      · have hWp : MDiffAt (T% W) (S.maxGeo p r).proj := by rwa [← hw_J₁ hr₁]
        have h1 :=
          ((S.isGeodesicVelocityCurveOn_maxGeo p).hasDerivWithinAt_g r hr₁ W hWp).hasDerivAt
          (hJ₁open.mem_nhds hr₁)
        have hEq : (fun x ↦ S.g (w x).proj (w x).snd (W (w x).proj)) =ᶠ[𝓝 r]
            fun x ↦ S.g (S.maxGeo p x).proj (S.maxGeo p x).snd (W (S.maxGeo p x).proj) :=
          Filter.eventually_of_mem (hJ₁open.mem_nhds hr₁) fun x hx ↦ by dsimp only; rw [hw_J₁ hx]
        rw [hw_J₁ hr₁]
        exact (h1.congr_of_eventuallyEq hEq).hasDerivWithinAt
      · have hWq : MDiffAt (T% W) (S.maxGeo q (r - s)).proj := by
          have h := congrArg TotalSpace.proj (hw_J₂ hr₂)
          exact h ▸ hW
        have h1 := (hshift_geo.hasDerivWithinAt_g r hr₂ W hWq).hasDerivAt (hJ₂open.mem_nhds hr₂)
        have hEq : (fun x ↦ S.g (w x).proj (w x).snd (W (w x).proj)) =ᶠ[𝓝 r]
            fun x ↦
              S.g (S.maxGeo q (x - s)).proj (S.maxGeo q (x -
              s)).snd (W (S.maxGeo q (x - s)).proj) :=
          Filter.eventually_of_mem (hJ₂open.mem_nhds hr₂) fun x hx ↦ by dsimp only; rw [hw_J₂ hx]
        rw [hw_J₂ hr₂]
        exact (h1.congr_of_eventuallyEq hEq).hasDerivWithinAt
  have hunion_ord : (J₁ ∪ J₂).OrdConnected :=
    (isPreconnected_iff_ordConnected.mp
      ((S.ordConnected_geoDomain p).isPreconnected.union' ⟨s, hs, hsJ₂⟩
        (by
          have : J₂.OrdConnected := by
            constructor; intro a ha b hb c hc
            exact (S.ordConnected_geoDomain q).out ha hb ⟨by linarith [hc.1], by linarith [hc.2]⟩
          exact this.isPreconnected)))
  have hw0 : w 0 = p := by rw [hw_J₁ (S.zero_mem_geoDomain p), S.maxGeo_zero]
  have ⟨hsub, hEq_w⟩ := S.maxGeo_eq_of_isGeodesicVelocityCurveOn_open
    (hJ₁open.union hJ₂open) hunion_ord (Or.inl (S.zero_mem_geoDomain p)) hw0 hw_geo
  have hst_mem : s + t ∈ J₁ ∪ J₂ := Or.inr (by simpa [J₂] using ht)
  refine ⟨hsub hst_mem, ?_⟩
  rw [hEq_w hst_mem, hw_J₂ (by simpa [J₂] using ht)]
  simp

/-- **Completeness link:** if a geodesic velocity curve `u` with `u 0 = p` is defined on `[0, ∞)`,
then `[0, ∞) ⊆ S.geoDomain p` and `S.maxGeo p t = u t` for all `t ≥ 0`. -/
theorem Ici_subset_geoDomain_of_isGeodesicVelocityCurveOn [T2Space M] [I.Boundaryless]
    {p : TangentBundle I M} {u : ℝ → TangentBundle I M}
    (hu0 : u 0 = p) (hu : S.IsGeodesicVelocityCurveOn u (Ici 0)) :
    Ici (0 : ℝ) ⊆ S.geoDomain p ∧ EqOn (S.maxGeo p) u (Ici 0) := by
  obtain ⟨ε, v, hε, hv0, hv⟩ := S.exists_local_geodesic p
  have hEq_pos : EqOn v u (Ico 0 ε) := by
    have hconn : IsPreconnected (Ico (0 : ℝ) ε) := ordConnected_Ico.isPreconnected
    have huniq : UniqueDiffOn ℝ (Ico (0 : ℝ) ε) := uniqueDiffOn_Ico 0 ε
    exact S.isGeodesicVelocityCurveOn_unique hconn huniq
      (hv.mono (Ico_subset_Ioo_left (by linarith)))
      (hu.mono Ico_subset_Ici_self) ⟨le_rfl, hε⟩ (hv0.trans hu0.symm)
  classical
  let w : ℝ → TangentBundle I M := fun t ↦ if 0 ≤ t then u t else v t
  have hw_Ici : EqOn w u (Ici 0) := fun t ht ↦ by simp only [w, show 0 ≤ t from ht, ↓reduceIte]
  have hw_Ioo : EqOn w v (Ioo (-ε) ε) := fun t ht ↦ by
    by_cases h0 : 0 ≤ t
    · simp only [w, h0, ↓reduceIte]; exact (hEq_pos ⟨h0, ht.2⟩).symm
    · simp only [w, h0, ↓reduceIte]
  have hw_geo : S.IsGeodesicVelocityCurveOn w (Ioi (-ε)) := by
    refine ⟨fun t ht ↦ ?_, fun t ht W hW ↦ ?_⟩
    · by_cases hlt : t < ε
      · have htIoo : t ∈ Ioo (-ε) ε := ⟨ht, hlt⟩
        have h1 := (hv.hasMFDerivWithinAt_proj t htIoo).hasMFDerivAt (isOpen_Ioo.mem_nhds htIoo)
        have hEq : (fun x ↦ (w x).proj) =ᶠ[𝓝 t] fun x ↦ (v x).proj :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htIoo) fun x hx ↦
            congrArg TotalSpace.proj (hw_Ioo hx)
        rw [hw_Ioo htIoo]
        exact (h1.congr_of_eventuallyEq hEq).hasMFDerivWithinAt
      · have hpos : 0 < t := lt_of_lt_of_le hε (not_lt.mp hlt)
        have h1 := (hu.hasMFDerivWithinAt_proj t hpos.le).hasMFDerivAt (Ici_mem_nhds hpos)
        have hEq : (fun x ↦ (w x).proj) =ᶠ[𝓝 t] fun x ↦ (u x).proj :=
          Filter.eventually_of_mem (Ici_mem_nhds hpos) fun x hx ↦
            congrArg TotalSpace.proj (hw_Ici hx)
        rw [hw_Ici hpos.le]
        exact (h1.congr_of_eventuallyEq hEq).hasMFDerivWithinAt
    · by_cases hlt : t < ε
      · have htIoo : t ∈ Ioo (-ε) ε := ⟨ht, hlt⟩
        have hWv : MDiffAt (T% W) (v t).proj := by rwa [← hw_Ioo htIoo]
        have h1 := (hv.hasDerivWithinAt_g t htIoo W hWv).hasDerivAt (isOpen_Ioo.mem_nhds htIoo)
        have hEq : (fun x ↦ S.g (w x).proj (w x).snd (W (w x).proj)) =ᶠ[𝓝 t]
            fun x ↦ S.g (v x).proj (v x).snd (W (v x).proj) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htIoo) fun x hx ↦
            by dsimp only; rw [hw_Ioo hx]
        rw [hw_Ioo htIoo]
        exact (h1.congr_of_eventuallyEq hEq).hasDerivWithinAt
      · have hpos : 0 < t := lt_of_lt_of_le hε (not_lt.mp hlt)
        have hWu : MDiffAt (T% W) (u t).proj := by rwa [← hw_Ici hpos.le]
        have h1 := (hu.hasDerivWithinAt_g t hpos.le W hWu).hasDerivAt (Ici_mem_nhds hpos)
        have hEq : (fun x ↦ S.g (w x).proj (w x).snd (W (w x).proj)) =ᶠ[𝓝 t]
            fun x ↦ S.g (u x).proj (u x).snd (W (u x).proj) :=
          Filter.eventually_of_mem (Ici_mem_nhds hpos) fun x hx ↦ by dsimp only; rw [hw_Ici hx]
        rw [hw_Ici hpos.le]
        exact (h1.congr_of_eventuallyEq hEq).hasDerivWithinAt
  have h0Ioi : (0 : ℝ) ∈ Ioi (-ε) := by change -ε < 0; linarith
  have hw0 : w 0 = p := by simp [w, hu0]
  have ⟨hsub, hEq⟩ := S.maxGeo_eq_of_isGeodesicVelocityCurveOn_open (p := p) isOpen_Ioi
    ordConnected_Ioi h0Ioi hw0 hw_geo
  refine ⟨fun t ht ↦ hsub (lt_of_lt_of_le (by linarith) ht), fun t ht ↦ ?_⟩
  exact (hEq (lt_of_lt_of_le (by linarith) ht)).trans (hw_Ici ht)

/-- **Local openness and smoothness of `maxGeo` near `(0, p₀)`**: for every `p₀ : TangentBundle I
M`,
there is `ε > 0` and an open neighborhood `W` of `p₀` in `TangentBundle I M` such that
`Ioo (-ε) ε ×ˢ W ⊆ {(t, p) | t ∈ S.geoDomain p}` and `(t, p) ↦ S.maxGeo p t` is `C^∞` on
`Ioo (-ε) ε ×ˢ W`. -/
theorem exists_open_contMDiffOn_maxGeo_zero [T2Space M] [I.Boundaryless]
    (p₀ : TangentBundle I M) :
    ∃ (ε : ℝ) (W : Set (TangentBundle I M)),
      0 < ε ∧ IsOpen W ∧ p₀ ∈ W ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ p ∈ W, t ∈ S.geoDomain p) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
        (fun x : ℝ × TangentBundle I M ↦ S.maxGeo x.2 x.1) (Ioo (-ε) ε ×ˢ W) := by
  set q := p₀.proj
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  set v₀ : E := e.continuousLinearMapAt ℝ q p₀.snd
  obtain ⟨ε, r, δ, Φ, hε, hr, hδ, hrsub, hΦ_sm, hΦ0, hΦode⟩ :=
    S.exists_chartGeodesicFlow q (mem_extChartAt_target q)
  -- Define `W := {p ∈ e.source | φ p.proj ∈ ball (φ q) r ∧ (e p).2 ∈ ball v₀ δ}`.
  let ψTM : TangentBundle I M → E × E := fun p ↦ (φ p.proj, (e p).2)
  have hψTM_sm : ContMDiffOn I.tangent 𝓘(ℝ, E × E) ∞ ψTM e.source := by
    have hproj_sm : ContMDiffOn I.tangent I ∞ (TotalSpace.proj : TangentBundle I M → M) e.source :=
      (contMDiff_proj (TangentSpace I)).contMDiffOn
    have h1 : ContMDiffOn I.tangent 𝓘(ℝ, E) ∞ (fun p : TangentBundle I M ↦ φ p.proj) e.source := by
      intro p hp
      have hpsrc : p.proj ∈ (chartAt H q).source := by
        simpa [e, TangentBundle.trivializationAt_baseSet, e.source_eq] using hp
      exact (contMDiffAt_extChartAt' hpsrc).comp_contMDiffWithinAt p (hproj_sm p hp)
    have h2 : ContMDiffOn I.tangent 𝓘(ℝ, E) ∞ (fun p : TangentBundle I M ↦ (e p).2) e.source :=
      (contMDiffOn_snd (s := univ)).comp (e.contMDiffOn (n := ∞)) (fun _ _ ↦ mem_univ _)
    exact h1.prodMk_space h2
  let W : Set (TangentBundle I M) := e.source ∩ ψTM ⁻¹' (ball (φ q) r ×ˢ ball v₀ δ)
  have hW_open : IsOpen W :=
    hψTM_sm.continuousOn.isOpen_inter_preimage e.open_source (isOpen_ball.prod isOpen_ball)
  have hp₀W : p₀ ∈ W := by
    have hqbase : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
    refine ⟨by simpa [e.source_eq] using hqbase, mem_ball_self hr, ?_⟩
    have hv₀_eq : (e p₀).2 = v₀ := (e.continuousLinearMapAt_apply_of_mem ℝ hqbase p₀.snd).symm
    rw [hv₀_eq]; exact mem_ball_self hδ
  let ψInv : E × E → TangentBundle I M := fun z ↦ ⟨φ.symm z.1, e.symmL ℝ (φ.symm z.1) z.2⟩
  have hψInv_sm : ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞ ψInv (φ.target ×ˢ univ) := by
    have hmaps_src : MapsTo ψInv (φ.target ×ˢ univ) e.source := fun z hz ↦ by
      rw [e.source_eq]
      simpa [ψInv, e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using
        φ.map_target hz.1
    rw [e.contMDiffOn_iff hmaps_src]
    refine ⟨?_, ?_⟩
    · exact (contMDiffOn_extChartAt_symm (I := I) (n := ∞) q).comp
        (contMDiffOn_iff_contDiffOn.mpr contDiffOn_fst) (fun z hz ↦ hz.1)
    · have hEq : EqOn (fun z : E × E ↦ (e (ψInv z)).2) Prod.snd (φ.target ×ˢ univ) := by
        intro z hz
        have hzbase : φ.symm z.1 ∈ e.baseSet := by
          simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using
            φ.map_target hz.1
        dsimp only [ψInv]
        rw [Trivialization.symmL_apply e hzbase, e.apply_mk_symm hzbase]
      exact (contMDiffOn_iff_contDiffOn.mpr contDiffOn_snd).congr hEq
  have hmax_eq : ∀ p ∈ W, Ioo (-ε) ε ⊆ S.geoDomain p ∧
      EqOn (S.maxGeo p) (fun t ↦ ψInv (Φ t (ψTM p))) (Ioo (-ε) ε) := by
    intro p hp
    obtain ⟨px, pv⟩ := p
    have hpbase : px ∈ e.baseSet := by simpa [e.source_eq] using hp.1
    have hpsrc : px ∈ (chartAt H q).source := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hpbase
    have hu0 : ψInv (Φ 0 (ψTM ⟨px, pv⟩)) = ⟨px, pv⟩ := by
      have h1 : (ψInv (Φ 0 (ψTM ⟨px, pv⟩))).proj = px := by
        rw [hΦ0 _ hp.2]
        exact φ.left_inv (by simpa [φ, extChartAt_source] using hpsrc)
      have hs1 : ψInv (Φ 0 (ψTM ⟨px, pv⟩)) ∈ e.source := by
        rw [e.source_eq]
        change (ψInv (Φ 0 (ψTM ⟨px, pv⟩))).proj ∈ e.baseSet
        rw [h1]; exact hpbase
      have hs2 : (⟨px, pv⟩ : TangentBundle I M) ∈ e.source := hp.1
      apply e.injOn hs1 hs2
      change e (ψInv (Φ 0 (ψTM ⟨px, pv⟩))) = e ⟨px, pv⟩
      rw [← e.mk_proj_snd hs1, ← e.mk_proj_snd hs2]
      refine Prod.ext h1 ?_
      have hbase0 : (ψInv (Φ 0 (ψTM ⟨px, pv⟩))).proj ∈ e.baseSet := by rw [h1]; exact hpbase
      dsimp only [ψInv] at hbase0 ⊢
      rw [Trivialization.symmL_apply e hbase0, e.apply_mk_symm hbase0, hΦ0 _ hp.2]
    have hsrc : ∀ t ∈ Ioo (-ε) ε, (ψInv (Φ t (ψTM ⟨px, pv⟩))).proj ∈ (chartAt H q).source :=
      fun t ht ↦ by
        simpa [ψInv, φ, extChartAt_source] using φ.map_target (hΦode t ht _ hp.2).1
    have hgeo : S.IsGeodesicVelocityCurveOn (fun t ↦ ψInv (Φ t (ψTM ⟨px, pv⟩))) (Ioo (-ε) ε) := by
      rw [S.isGeodesicVelocityCurveOn_iff_coord isOpen_Ioo.uniqueDiffOn hsrc]
      have hα_eq : ∀ t ∈ Ioo (-ε) ε, φ (ψInv (Φ t (ψTM ⟨px, pv⟩))).proj = (Φ t (ψTM ⟨px, pv⟩)).1 :=
        fun t ht ↦ φ.right_inv (hΦode t ht _ hp.2).1
      have hv_eq : ∀ t ∈ Ioo (-ε) ε,
          e.continuousLinearMapAt ℝ (ψInv (Φ t (ψTM ⟨px, pv⟩))).proj
            (ψInv (Φ t (ψTM ⟨px, pv⟩))).snd = (Φ t (ψTM ⟨px, pv⟩)).2 := fun t ht ↦ by
        have hbase : (ψInv (Φ t (ψTM ⟨px, pv⟩))).proj ∈ e.baseSet := by
          simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc t ht
        dsimp only [ψInv, e] at hbase ⊢
        rw [Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) q) hbase,
          (trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem ℝ hbase,
          (trivializationAt E (TangentSpace I) q).apply_mk_symm hbase]
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · exact (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t
          (hΦode t ht _ hp.2).2).hasDerivWithinAt.congr (fun s hs ↦ hα_eq s hs)
          (hα_eq t ht)).congr_deriv (hv_eq t ht).symm
      · refine (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t
          (hΦode t ht _ hp.2).2).hasDerivWithinAt.congr (fun s hs ↦ hv_eq s hs)
          (hv_eq t ht)).congr_deriv ?_
        change -S.christoffel q (Φ t (ψTM ⟨px, pv⟩)).1 (Φ t (ψTM ⟨px, pv⟩)).2
            (Φ t (ψTM ⟨px, pv⟩)).2 =
          -S.christoffel q (φ (ψInv (Φ t (ψTM ⟨px, pv⟩))).proj)
            (e.continuousLinearMapAt ℝ (ψInv (Φ t (ψTM ⟨px, pv⟩))).proj
              (ψInv (Φ t (ψTM ⟨px, pv⟩))).snd)
            (e.continuousLinearMapAt ℝ (ψInv (Φ t (ψTM ⟨px, pv⟩))).proj
              (ψInv (Φ t (ψTM ⟨px, pv⟩))).snd)
        rw [hα_eq t ht, hv_eq t ht]
    exact S.maxGeo_eq_of_isGeodesicVelocityCurveOn_open isOpen_Ioo ordConnected_Ioo
      ⟨by linarith, hε⟩ hu0 hgeo
  refine ⟨ε, W, hε, hW_open, hp₀W, fun t ht p hp ↦ (hmax_eq p hp).1 ht, ?_⟩
  have hcomp_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
      (fun x : ℝ × TangentBundle I M ↦ ψInv (Φ x.1 (ψTM x.2))) (Ioo (-ε) ε ×ˢ W) := by
    have hpair : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ × E × E) ∞
        (fun x : ℝ × TangentBundle I M ↦ (x.1, ψTM x.2)) (Ioo (-ε) ε ×ˢ W) :=
      contMDiffOn_fst.prodMk_space
        ((hψTM_sm.mono inter_subset_left).comp contMDiffOn_snd
          (fun (x : ℝ × TangentBundle I M) (hx : x ∈ Ioo (-ε) ε ×ˢ W) ↦ hx.2))
    have hΦ_m : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, E × E) ∞
        (fun x : ℝ × TangentBundle I M ↦ Φ x.1 (ψTM x.2)) (Ioo (-ε) ε ×ˢ W) :=
      (contMDiffOn_iff_contDiffOn.mpr hΦ_sm).comp hpair (fun x hx ↦ ⟨hx.1, hx.2.2⟩)
    exact hψInv_sm.comp hΦ_m (fun x hx ↦ ⟨(hΦode x.1 hx.1 _ hx.2.2).1, mem_univ _⟩)
  exact hcomp_sm.congr fun x hx ↦ (hmax_eq x.2 hx.2).2 hx.1

/-- **Global openness and smoothness of the maximal geodesic flow.**
For any `p₀ : TangentBundle I M` and `t₀ ∈ S.geoDomain p₀`, there exists an open neighborhood
`U ×ˢ W` of `(t₀, p₀)` in `ℝ × TangentBundle I M` contained in `{(t, p) | t ∈ S.geoDomain p}`
such that `(t, p) ↦ S.maxGeo p t` is `C^∞` on `U ×ˢ W`. -/
theorem exists_open_contMDiffOn_maxGeo [T2Space M] [I.Boundaryless]
    (p₀ : TangentBundle I M) {t₀ : ℝ} (ht₀ : t₀ ∈ S.geoDomain p₀) :
    ∃ (U : Set ℝ) (W : Set (TangentBundle I M)),
      IsOpen U ∧ t₀ ∈ U ∧ IsOpen W ∧ p₀ ∈ W ∧
      (∀ t ∈ U, ∀ p ∈ W, t ∈ S.geoDomain p) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
        (fun x : ℝ × TangentBundle I M ↦ S.maxGeo x.2 x.1) (U ×ˢ W) := by
  -- Prove by finite step-chaining along `[0, t₀]` (or `[t₀, 0]`) via
  -- `exists_open_contMDiffOn_maxGeo_zero`.
  have hstep_pos : ∀ (N : ℕ) (p : TangentBundle I M) (a : ℝ),
      (∀ k : ℕ, k ≤ N → ((k : ℝ) * a) ∈ S.geoDomain p) →
      (∀ k : ℕ, k < N →
        ∃ (ε : ℝ) (W : Set (TangentBundle I M)),
          |a| < ε ∧ IsOpen W ∧ S.maxGeo p ((k : ℝ) * a) ∈ W ∧
          (∀ t ∈ Ioo (-ε) ε, ∀ q ∈ W, t ∈ S.geoDomain q) ∧
          ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
            (fun x : ℝ × TangentBundle I M ↦ S.maxGeo x.2 x.1) (Ioo (-ε) ε ×ˢ W)) →
      ∃ W : Set (TangentBundle I M), IsOpen W ∧ p ∈ W ∧
        (∀ q ∈ W, (N : ℝ) * a ∈ S.geoDomain q) ∧
        ContMDiffOn I.tangent I.tangent ∞ (fun q ↦ S.maxGeo q ((N : ℝ) * a)) W := by
    intro N
    induction N with
    | zero =>
      intro p a _ _
      refine ⟨univ, isOpen_univ, mem_univ p, fun q _ ↦ by simpa using S.zero_mem_geoDomain q, ?_⟩
      exact contMDiffOn_id.congr fun q _ ↦ by simpa using S.maxGeo_zero q
    | succ k ih =>
      intro p a hdom hstep
      obtain ⟨W₁, hW₁open, hpW₁, hW₁dom, hW₁sm⟩ := ih p a
        (fun j hj ↦ hdom j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
      obtain ⟨ε, W₂, haε, hW₂open, hpkW₂, hW₂dom, hW₂sm⟩ := hstep k (Nat.lt_succ_self k)
      set W := W₁ ∩ (fun q ↦ S.maxGeo q ((k : ℝ) * a)) ⁻¹' W₂
      have hWopen : IsOpen W := hW₁sm.continuousOn.isOpen_inter_preimage hW₁open hW₂open
      have hpW : p ∈ W := ⟨hpW₁, hpkW₂⟩
      have ha_mem : a ∈ Ioo (-ε) ε := abs_lt.mp haε
      have hWdom : ∀ q ∈ W, ((k + 1 : ℕ) : ℝ) * a ∈ S.geoDomain q ∧
          S.maxGeo q (((k + 1 : ℕ) : ℝ) * a) = S.maxGeo (S.maxGeo q ((k : ℝ) * a)) a := by
        intro q hq
        have h1 := S.maxGeo_add (hW₁dom q hq.1) (hW₂dom a ha_mem _ hq.2)
        have hka : (k : ℝ) * a + a = ((k + 1 : ℕ) : ℝ) * a := by push_cast; ring
        rwa [hka] at h1
      refine ⟨W, hWopen, hpW, fun q hq ↦ (hWdom q hq).1, ?_⟩
      have hcomp : ContMDiffOn I.tangent I.tangent ∞
          (fun q ↦ S.maxGeo (S.maxGeo q ((k : ℝ) * a)) a) W :=
        hW₂sm.comp (contMDiffOn_const.prodMk (hW₁sm.mono inter_subset_left))
          (fun q hq ↦ ⟨ha_mem, hq.2⟩)
      exact hcomp.congr fun q hq ↦ (hWdom q hq).2
  -- Cover the compact segment between `0` and `t₀` by local flow boxes to get a uniform `δ > 0`.
  set K : Set ℝ := Icc (min 0 t₀) (max 0 t₀)
  have hK_sub : K ⊆ S.geoDomain p₀ := fun r hr ↦
    (S.ordConnected_geoDomain p₀).out
      (by
        rcases min_choice 0 t₀ with h | h <;> rw [h]
        · exact S.zero_mem_geoDomain p₀
        · exact ht₀)
      (by
        rcases max_choice 0 t₀ with h | h <;> rw [h]
        · exact S.zero_mem_geoDomain p₀
        · exact ht₀)
      hr
  have hbox (r : ℝ) := S.exists_open_contMDiffOn_maxGeo_zero (S.maxGeo p₀ r)
  -- Use Lebesgue number on `K` for the open cover `{Ioo (r - ε_r/2) (r + ε_r/2) | r ∈ K}`.
  have hopen_cov : ∀ r : K,
    IsOpen (Ioo (r.1 - (hbox r.1).choose / 2) (r.1 + (hbox r.1).choose / 2)) :=
    fun _ ↦ isOpen_Ioo
  have hcov : K ⊆ ⋃ r : K, Ioo (r.1 - (hbox r.1).choose / 2) (r.1 + (hbox r.1).choose / 2) :=
    fun r hr ↦ mem_iUnion.mpr ⟨⟨r, hr⟩, by
      have hε : 0 < (hbox r).choose := (hbox r).choose_spec.choose_spec.1
      exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen_cov hcov
  -- Pull back the local flow boxes along the continuous curve `r ↦ S.maxGeo p₀ r` on `K`.
  have hcont_K : ContinuousOn (S.maxGeo p₀) K :=
    ((S.isGeodesicVelocityCurveOn_maxGeo p₀).continuousOn (S.isOpen_geoDomain p₀).uniqueDiffOn).mono
      hK_sub
  let V (r : K) : Set ℝ :=
    Ioo (r.1 - (hbox r.1).choose / 2) (r.1 + (hbox r.1).choose / 2) ∩
      (S.maxGeo p₀ ⁻¹' (hbox r.1).choose_spec.choose)
  have hV_open_in_K : ∀ r : K, ∃ U : Set ℝ, IsOpen U ∧ K ∩ U = K ∩ V r := by
    intro r
    have hW_open : IsOpen (hbox r.1).choose_spec.choose :=
      (hbox r.1).choose_spec.choose_spec.2.1
    obtain ⟨U₀, hU₀open, hU₀eq⟩ := continuousOn_iff'.mp hcont_K _ hW_open
    refine ⟨Ioo (r.1 - (hbox r.1).choose / 2) (r.1 + (hbox r.1).choose / 2) ∩ U₀,
      isOpen_Ioo.inter hU₀open, ?_⟩
    ext x
    simp only [mem_inter_iff, V]
    have hx := congrArg (x ∈ ·) hU₀eq
    simp only [mem_inter_iff, mem_preimage, eq_iff_iff] at hx
    tauto
  let Ucov (r : K) : Set ℝ := (hV_open_in_K r).choose
  have hUcov_open : ∀ r : K, IsOpen (Ucov r) := fun r ↦ (hV_open_in_K r).choose_spec.1
  have hUcov_cov : K ⊆ ⋃ r : K, Ucov r := fun r hr ↦ by
    refine mem_iUnion.mpr ⟨⟨r, hr⟩, ?_⟩
    have hmem : r ∈ K ∩ V ⟨r, hr⟩ := ⟨hr, ⟨⟨by linarith [(hbox r).choose_spec.choose_spec.1],
      by linarith [(hbox r).choose_spec.choose_spec.1]⟩,
      (hbox r).choose_spec.choose_spec.2.2.1⟩⟩
    rw [← (hV_open_in_K ⟨r, hr⟩).choose_spec.2] at hmem
    exact hmem.2
  obtain ⟨δ₂, hδ₂, hleb₂⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hUcov_open hUcov_cov
  by_cases ht₀0 : t₀ = 0
  · subst ht₀0
    obtain ⟨ε, W, hε, hWopen, hp₀W, hdom, hsm⟩ := S.exists_open_contMDiffOn_maxGeo_zero p₀
    exact ⟨Ioo (-ε) ε, W, isOpen_Ioo, ⟨by linarith, hε⟩, hWopen, hp₀W, hdom, hsm⟩
  -- For `t₀ ≠ 0`, `K` has length `|t₀| > 0`, so every `x ∈ K` with `ball x δ₂ ⊆ Ucov r₀` contains
  -- an interval of length at least `min δ₂ |t₀|` inside `K ∩ V r₀`, giving `min δ₂ |t₀| ≤ ε_{r₀}`.
  set η : ℝ := min δ₂ |t₀|
  have hη : 0 < η := lt_min hδ₂ (abs_pos.mpr ht₀0)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |t₀| / η)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos (mul_pos two_pos (abs_pos.mpr ht₀0)) hη]
  set a : ℝ := t₀ / (N : ℝ)
  have ha_abs : |a| < η / 2 := by
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have h1 := (div_lt_iff₀ hη).mp hN
    linarith
  have hNa : (N : ℝ) * a = t₀ := by
    dsimp [a]; field_simp [Nat.cast_ne_zero.mpr hNpos.ne']
  have hka_K : ∀ k ≤ N, (k : ℝ) * a ∈ K := fun k hk ↦ by
    have hkN : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N),
        (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (Nat.cast_le.mpr hk)⟩
    have hka_eq : (k : ℝ) * a = ((k : ℝ) / (N : ℝ)) * t₀ := by dsimp [a]; ring
    rw [hka_eq]
    rcases le_total 0 t₀ with hle | hle
    · refine ⟨?_, ?_⟩
      · rw [min_eq_left hle]; exact mul_nonneg hkN.1 hle
      · rw [max_eq_right hle]; nlinarith [hkN.2]
    · refine ⟨?_, ?_⟩
      · rw [min_eq_right hle]; nlinarith [hkN.2]
      · rw [max_eq_left hle]; exact mul_nonpos_of_nonneg_of_nonpos hkN.1 hle
  -- Now apply `hstep_pos` to reach `t₀ = N * a`, then compose with
  -- `exists_open_contMDiffOn_maxGeo_zero` at `S.maxGeo p₀ t₀`.
  obtain ⟨W_end, hW_end_open, hp₀_Wend, hWend_dom, hWend_sm⟩ := hstep_pos N p₀ a
    (fun k hk ↦ hK_sub (hka_K k hk))
    (fun k hk ↦ by
      have hmemK := hka_K k hk.le
      obtain ⟨r₀, hr₀⟩ := hleb₂ ((k : ℝ) * a) hmemK
      set ε₀ := (hbox r₀.1).choose
      set W₀ := (hbox r₀.1).choose_spec.choose
      have hspec := (hbox r₀.1).choose_spec.choose_spec
      have hka_in_V : (k : ℝ) * a ∈ V r₀ := by
        have h1 : (k : ℝ) * a ∈ K ∩ Ucov r₀ := ⟨hmemK, hr₀ (mem_ball_self hδ₂)⟩
        rw [(hV_open_in_K r₀).choose_spec.2] at h1
        exact h1.2
      -- Also `((k + 1) : ℝ) * a ∈ K ∩ ball (k * a) δ₂`, so BOTH `k * a` and `(k + 1) * a` lie in
      -- `Ioo (r₀ - ε₀/2) (r₀ + ε₀/2)`, which forces `|a| < ε₀`.
      have hka1_in_V : ((k + 1 : ℕ) : ℝ) * a ∈ V r₀ := by
        have hball : ((k + 1 : ℕ) : ℝ) * a ∈ ball ((k : ℝ) * a) δ₂ := by
          rw [mem_ball, Real.dist_eq]
          have hdiff : ((k + 1 : ℕ) : ℝ) * a - (k : ℝ) * a = a := by push_cast; ring
          rw [hdiff]
          exact ha_abs.trans_le (by linarith [min_le_left δ₂ |t₀|])
        have h1 : ((k + 1 : ℕ) : ℝ) * a ∈ K ∩ Ucov r₀ := ⟨hka_K (k + 1) hk, hr₀ hball⟩
        rw [(hV_open_in_K r₀).choose_spec.2] at h1
        exact h1.2
      have ha_lt_ε₀ : |a| < ε₀ := by
        have h1 := hka_in_V.1
        have h2 := hka1_in_V.1
        have hdiff : ((k + 1 : ℕ) : ℝ) * a - (k : ℝ) * a = a := by push_cast; ring
        rw [← hdiff, abs_lt]
        exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
      exact ⟨ε₀, W₀, ha_lt_ε₀, hspec.2.1, hka_in_V.2, hspec.2.2.2.1, hspec.2.2.2.2⟩)
  -- Finally compose `q ↦ S.maxGeo q t₀` with a local flow box at `S.maxGeo p₀ t₀`.
  rw [hNa] at hWend_dom hWend_sm
  obtain ⟨εf, Wf, hεf, hWfopen, hpt₀Wf, hWfdom, hWfsm⟩ :=
    S.exists_open_contMDiffOn_maxGeo_zero (S.maxGeo p₀ t₀)
  set W := W_end ∩ (fun q ↦ S.maxGeo q t₀) ⁻¹' Wf
  have hWopen : IsOpen W := hWend_sm.continuousOn.isOpen_inter_preimage hW_end_open hWfopen
  have hp₀W : p₀ ∈ W := ⟨hp₀_Wend, hpt₀Wf⟩
  set U := Ioo (t₀ - εf) (t₀ + εf)
  have hUopen : IsOpen U := isOpen_Ioo
  have ht₀U : t₀ ∈ U := ⟨by linarith, by linarith⟩
  have hadd : ∀ t ∈ U, ∀ p ∈ W, t ∈ S.geoDomain p ∧
      S.maxGeo p t = S.maxGeo (S.maxGeo p t₀) (t - t₀) := by
    intro t ht p hp
    have hsub_mem : t - t₀ ∈ Ioo (-εf) εf := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := S.maxGeo_add (hWend_dom p hp.1) (hWfdom (t - t₀) hsub_mem _ hp.2)
    simpa [add_sub_cancel] using h1
  refine ⟨U, W, hUopen, ht₀U, hWopen, hp₀W, fun t ht p hp ↦ (hadd t ht p hp).1, ?_⟩
  have hcomp : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
      (fun x : ℝ × TangentBundle I M ↦ S.maxGeo (S.maxGeo x.2 t₀) (x.1 - t₀)) (U ×ˢ W) := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) 𝓘(ℝ, ℝ) ∞
        (fun x : ℝ × TangentBundle I M ↦ x.1 - t₀) (U ×ˢ W) :=
      (contMDiffOn_iff_contDiffOn.mpr
        (contDiffOn_id.sub (contDiffOn_const (c := t₀)) (s := univ))).comp
        (contMDiffOn_fst (s := U ×ˢ W)) (fun _ _ ↦ mem_univ _)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
        (fun x : ℝ × TangentBundle I M ↦ S.maxGeo x.2 t₀) (U ×ˢ W) :=
      (hWend_sm.mono inter_subset_left).comp contMDiffOn_snd (fun _ hx ↦ hx.2)
    exact hWfsm.comp (h1.prodMk h2) (fun x hx ↦
      ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2.2⟩)
  exact hcomp.congr fun x hx ↦ (hadd x.1 hx.1 x.2 hx.2).2

/-- The open domain `{(t, p) | t ∈ S.geoDomain p}` of the maximal geodesic flow in
`ℝ × TangentBundle I M`. -/
def geoFlowDomain : Set (ℝ × TangentBundle I M) :=
  {x | x.1 ∈ S.geoDomain x.2}

theorem isOpen_geoFlowDomain [T2Space M] [I.Boundaryless] : IsOpen S.geoFlowDomain := by
  rw [isOpen_iff_mem_nhds]
  intro ⟨t₀, p₀⟩ hmem
  obtain ⟨U, W, hU, ht₀, hW, hp₀, hdom, _⟩ := S.exists_open_contMDiffOn_maxGeo p₀ hmem
  exact Filter.mem_of_superset ((hU.prod hW).mem_nhds ⟨ht₀, hp₀⟩) fun ⟨t, p⟩ ⟨ht, hp⟩ ↦
    hdom t ht p hp

theorem contMDiffOn_maxGeo [T2Space M] [I.Boundaryless] :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞
      (fun x : ℝ × TangentBundle I M ↦ S.maxGeo x.2 x.1) S.geoFlowDomain := by
  intro ⟨t₀, p₀⟩ hmem
  obtain ⟨U, W, hU, ht₀, hW, hp₀, _, hsm⟩ := S.exists_open_contMDiffOn_maxGeo p₀ hmem
  exact (hsm.contMDiffAt ((hU.prod hW).mem_nhds ⟨ht₀, hp₀⟩)).contMDiffWithinAt

/-- Smoothness of the exponential map `(t, p) ↦ (S.maxGeo p t).proj` on `S.geoFlowDomain`. -/
theorem contMDiffOn_maxGeo_proj [T2Space M] [I.Boundaryless] :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I ∞
      (fun x : ℝ × TangentBundle I M ↦ (S.maxGeo x.2 x.1).proj) S.geoFlowDomain :=
  (contMDiff_proj (TangentSpace I)).comp_contMDiffOn S.contMDiffOn_maxGeo

/-- Scaling law for `maxGeo`: for any `c : ℝ` and `t : ℝ` with `c * t ∈ S.geoDomain p`, we have
`t ∈ S.geoDomain ⟨p.proj, c • p.snd⟩` and
`S.maxGeo ⟨p.proj, c • p.snd⟩ t = ⟨(S.maxGeo p (c * t)).proj, c • (S.maxGeo p (c * t)).snd⟩`. -/
theorem maxGeo_smul [T2Space M] [I.Boundaryless] (p : TangentBundle I M) (c t : ℝ)
    (hct : c * t ∈ S.geoDomain p) :
    t ∈ S.geoDomain ⟨p.proj, c • p.snd⟩ ∧
    S.maxGeo ⟨p.proj, c • p.snd⟩ t =
      ⟨(S.maxGeo p (c * t)).proj, c • (S.maxGeo p (c * t)).snd⟩ := by
  by_cases hc : c = 0
  · subst hc
    have hconst := S.isGeodesicVelocityCurveOn_const p.proj univ
    have ⟨hsub, hEq⟩ := S.maxGeo_eq_of_isGeodesicVelocityCurveOn_open isOpen_univ ordConnected_univ
      (mem_univ 0) rfl hconst
    refine ⟨by simpa only [zero_smul] using hsub (mem_univ t), ?_⟩
    have h1 : S.maxGeo ⟨p.proj, 0⟩ t = ⟨p.proj, 0⟩ := hEq (mem_univ t)
    have h0t : (0 : ℝ) * t = 0 := zero_mul t
    rw [zero_smul, h0t, S.maxGeo_zero, zero_smul]
    exact h1
  · set J : Set ℝ := (fun r ↦ c * r) ⁻¹' S.geoDomain p
    have hJopen : IsOpen J := (S.isOpen_geoDomain p).preimage (continuous_const.mul continuous_id)
    have hJord : J.OrdConnected := by
      constructor; intro a ha b hb r hr
      rcases lt_or_gt_of_ne hc with hcneg | hcpos
      · exact (S.ordConnected_geoDomain p).out hb ha ⟨by nlinarith [hr.2], by nlinarith [hr.1]⟩
      · exact (S.ordConnected_geoDomain p).out ha hb ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    have h0J : (0 : ℝ) ∈ J := by simpa [J] using S.zero_mem_geoDomain p
    have hgeo : S.IsGeodesicVelocityCurveOn
        (fun r ↦
          (⟨(S.maxGeo p (c * r)).proj, c • (S.maxGeo p (c * r)).snd⟩ : TangentBundle I M)) J := by
      have h1 := S.isGeodesicVelocityCurveOn_comp_affine (S.isGeodesicVelocityCurveOn_maxGeo p) c 0
      convert h1 using 1
      · funext r; rw [add_zero]
      · ext r; simp [J]
    have hu0 : (⟨(S.maxGeo p (c * 0)).proj, c • (S.maxGeo p (c * 0)).snd⟩ : TangentBundle I M) =
        ⟨p.proj, c • p.snd⟩ := by
      rw [mul_zero, S.maxGeo_zero]
    have ⟨hsub, hEq⟩ := S.maxGeo_eq_of_isGeodesicVelocityCurveOn_open hJopen hJord h0J hu0 hgeo
    exact ⟨hsub hct, hEq hct⟩

/-- Smoothness of a geodesic velocity curve `t ↦ (u t).proj` on `[a, b]`. -/
theorem contMDiffOn_proj_of_isGeodesicVelocityCurveOn [T2Space M] [I.Boundaryless]
    {u : ℝ → TangentBundle I M} {a b : ℝ} (hab : a < b)
    (hu : S.IsGeodesicVelocityCurveOn u (Icc a b)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t ↦ (u t).proj) (Icc a b) := by
  intro t₀ ht₀
  obtain ⟨ε, W, hε, _, hu_mem, hdom, hsm⟩ := S.exists_open_contMDiffOn_maxGeo_zero (u t₀)
  have hshift_t₀ : S.IsGeodesicVelocityCurveOn (fun r ↦
    u (r + t₀)) ((fun r ↦ r + t₀) ⁻¹' Icc a b) := by
    have h1 := S.isGeodesicVelocityCurveOn_comp_affine hu 1 t₀
    convert h1 using 1
    · funext r; rw [one_mul, one_smul]
    · ext r; simp
  set K : Set ℝ := (fun r ↦ r + t₀) ⁻¹' Icc a b ∩ Ioo (-ε) ε
  have hK_ord : K.OrdConnected :=
    (by
      constructor; intro x hx y hy r hr
      exact ⟨by linarith [hx.1, hr.1], by linarith [hy.2, hr.2]⟩ :
        ((fun r ↦ r + t₀) ⁻¹' Icc a b).OrdConnected).inter ordConnected_Ioo
  have hK_uniq : UniqueDiffOn ℝ K := by
    have hpre : (fun r ↦ r + t₀) ⁻¹' Icc a b = Icc (a - t₀) (b - t₀) := by
      ext r; simp only [mem_preimage, mem_Icc];
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    change UniqueDiffOn ℝ (((fun r ↦ r + t₀) ⁻¹' Icc a b) ∩ Ioo (-ε) ε)
    rw [hpre]
    intro r hr
    exact (uniqueDiffOn_Icc (by linarith : a - t₀ < b - t₀) r hr.1).inter (isOpen_Ioo.mem_nhds hr.2)
  have h0K : (0 : ℝ) ∈ K := ⟨by simpa using ht₀, ⟨by linarith, hε⟩⟩
  have hEq : EqOn (S.maxGeo (u t₀)) (fun r ↦ u (r + t₀)) K :=
    S.isGeodesicVelocityCurveOn_unique hK_ord.isPreconnected hK_uniq
      ((S.isGeodesicVelocityCurveOn_maxGeo (u t₀)).mono fun r hr ↦ hdom r hr.2 _ hu_mem)
      (hshift_t₀.mono inter_subset_left) h0K (by simp [S.maxGeo_zero])
  have hproj_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun r ↦ (S.maxGeo (u t₀) (r - t₀)).proj)
      (Ioo (t₀ - ε) (t₀ + ε)) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I.tangent) ∞
        (fun r : ℝ ↦ (r - t₀, u t₀)) (Ioo (t₀ - ε) (t₀ + ε)) :=
      (contMDiffOn_iff_contDiffOn.mpr (contDiffOn_id.sub contDiffOn_const)).prodMk contMDiffOn_const
    exact ((contMDiff_proj (TangentSpace I)).comp_contMDiffOn hsm).comp h1
      (fun r hr ↦ ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hu_mem⟩)
  have hat : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun r ↦ (S.maxGeo (u t₀) (r - t₀)).proj) t₀ :=
    hproj_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  refine hat.contMDiffWithinAt.congr_of_eventuallyEq ?_ (by simp [S.maxGeo_zero])
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (show t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) from
      ⟨by linarith, by linarith⟩)), self_mem_nhdsWithin] with r hr_oo hr_Icc
  have hrt : r - t₀ ∈ K := ⟨by simpa [sub_add_cancel] using hr_Icc,
    ⟨by linarith [hr_oo.1], by linarith [hr_oo.2]⟩⟩
  have h := congrArg TotalSpace.proj (hEq hrt)
  simpa [sub_add_cancel] using h.symm

end Spacetime

end Lorentzian
