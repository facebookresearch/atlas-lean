/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Raychaudhuri
public import MathlibExt.Geometry.Manifold.Lorentzian.TrappedSurface

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import MathlibExt.Geometry.Manifold.Lorentzian.GeodesicFlow

/-!
# Local smooth future null normal frame on a spacelike 2-surface

Given a spacelike immersion `ι : N → M` of a boundaryless 2-manifold into a finite-dimensional
spacetime `S`, a point `y₀ ∈ N`, a future null normal `k₀ ∈ T_{ι y₀} M`, a normal extension `K`
of `k₀`, and an induced orthonormal pair `(e₁, e₂)` at `y₀`, this module constructs:

* a smooth local parametrization `F : ℝ × ℝ → N` around `y₀` with `F (0, 0) = y₀`,
* a smooth local future null normal lift `ν : ℝ × ℝ → TangentBundle I M` over `ι ∘ F` with
  `ν (0, 0) = ⟨ι y₀, k₀⟩`,
* an opposite future null normal `l₀ ∈ T_{ι y₀} M` completing `(dι e₁, dι e₂, k₀, l₀)` to a null
  frame (`g(l₀, l₀) = 0`, `g(k₀, l₀) = -1`, `g(dι eᵢ, l₀) = 0`), and
* the symmetric 2×2 shape-operator matrix `B₀` of `ν` at `(0, 0)` satisfying `B₀ᵀ = B₀` and
  `B₀.trace = S.expansionOnPair I' ι y₀ K e₁ e₂`.
-/

@[expose] public section

open Bundle Set Filter Topology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Lorentzian

namespace Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### Smoothness helpers for `Real.sqrt` and maps into the tangent bundle -/

private lemma contDiffAt_sqrt_pos {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ Real.sqrt x := by
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) x :=
    Real.contDiffAt_rpow_const_of_ne hx.ne'
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ Real.sqrt_eq_rpow t)

private lemma inv_sqrt_mul_inv_sqrt_mul {r : ℝ} (hr : 0 < r) :
    (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r) = 1 := by
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hr.le, inv_mul_cancel₀ hr.ne']

private lemma hasDerivAt_prodMk' {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : ℝ → E₁} {g : ℝ → E₂} {f' : E₁} {g' : E₂}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x ↦ (f x, g x)) (f', g') t :=
  hf.prodMk hg

omit [FiniteDimensional ℝ E] in
/-- A map `p ↦ ⟨f p, e.symmL ℝ (f p) (v p)⟩` into `TangentBundle I M` is `C^∞` at `p₀` whenever
`f` and `v` are `C^∞` at `p₀` and `f p₀ ∈ e.baseSet`. -/
theorem contMDiffAt_trivSymmL {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
    {q : M} {f : P → M} {v : P → E} {p₀ : P}
    (hf : ContMDiffAt IP I ∞ f p₀)
    (hv : ContMDiffAt IP 𝓘(ℝ, E) ∞ v p₀)
    (hmem : f p₀ ∈ (trivializationAt E (TangentSpace I) q).baseSet) :
    ContMDiffAt IP I.tangent ∞
      (fun p ↦ (⟨f p, (trivializationAt E (TangentSpace I) q).symmL ℝ (f p) (v p)⟩ :
        TangentBundle I M)) p₀ := by
  let e := trivializationAt E (TangentSpace I) q
  let e₀ := trivializationAt E (TangentSpace I) (f p₀)
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨hf, ?_⟩
  have hmem₀ : f p₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f p₀)
  have hcc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun b : M ↦ (e.coordChangeL ℝ e₀ b : E →L[ℝ] E))
      (f p₀) :=
    contMDiffAt_coordChangeL hmem hmem₀
  have hcomp : ContMDiffAt IP 𝓘(ℝ, E) ∞ (fun p ↦
    (e.coordChangeL ℝ e₀ (f p) : E →L[ℝ] E) (v p)) p₀ :=
    (hcc.comp p₀ hf).clm_apply hv
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually ((e.open_baseSet.inter e₀.open_baseSet).mem_nhds
    ⟨hmem, hmem₀⟩)] with p hp
  let p_tot : TangentBundle I M := ⟨f p, e.symm (f p) (v p)⟩
  have hsym : (⟨f p, e.symmL ℝ (f p) (v p)⟩ : TangentBundle I M) = p_tot := by
    dsimp only [p_tot]; rw [Trivialization.symmL_apply e hp.1]
  have hsrc : p_tot ∈ e.source := by rw [e.source_eq]; exact hp.1
  have h1 := congrArg (fun x ↦ (e₀ x).2) hsym
  have h2 : (e₀ p_tot).2 = (e.coordChangeL ℝ e₀ (f p) : E →L[ℝ] E) (v p) := by
    have hcc_eq := e.coordChangeL_apply' (R := ℝ) e₀ hp (v p)
    have hsnd : (e p_tot).2 = v p := congrArg Prod.snd (e.apply_mk_symm hp.1 (v p))
    have hch := e.coordChange_apply_snd e₀ hsrc
    rw [hsnd] at hch
    exact hch.symm.trans hcc_eq.symm
  exact h1.trans h2

omit [FiniteDimensional ℝ E] in
/-- Scalar multiplication of a smooth map into `TangentBundle I M` by a smooth real function is
smooth into `TangentBundle I M`. -/
theorem contMDiffAt_smul_tangentBundle {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
    {r : P → ℝ} {w : P → TangentBundle I M} {p₀ : P}
    (hr : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞ r p₀)
    (hw : ContMDiffAt IP I.tangent ∞ w p₀) :
    ContMDiffAt IP I.tangent ∞
      (fun p ↦ (⟨(w p).proj, r p • (w p).snd⟩ : TangentBundle I M)) p₀ := by
  let e₀ := trivializationAt E (TangentSpace I) (w p₀).proj
  rw [contMDiffAt_totalSpace_iff] at hw ⊢
  refine ⟨hw.1, ?_⟩
  refine (hr.smul hw.2).congr_of_eventuallyEq ?_
  filter_upwards [hw.1.continuousAt.eventually
    (e₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (w p₀).proj))] with p hp
  exact (e₀.linear ℝ hp).map_smul (r p) (w p).snd

private lemma contDiffAt_metricInCoord_apply [I.Boundaryless] {S : Spacetime I M} {q : M}
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {α a b : U → E} {u₀ : U}
    (hα : ContDiffAt ℝ ∞ α u₀) (ha : ContDiffAt ℝ ∞ a u₀) (hb : ContDiffAt ℝ ∞ b u₀)
    (hmem : α u₀ ∈ (extChartAt I q).target) :
    ContDiffAt ℝ ∞ (fun u ↦ S.metricInCoord q (α u) (a u) (b u)) u₀ := by
  let bas := Module.finBasis ℝ E
  have hEq : (fun u ↦ S.metricInCoord q (α u) (a u) (b u)) =
      fun u ↦ ∑ i, ∑ j, (bas.repr (a u) i * bas.repr (b u) j) *
        S.metricInCoord q (α u) (bas i) (bas j) := by
    funext u
    conv_lhs => rw [← bas.sum_repr (a u), ← bas.sum_repr (b u)]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hEq]
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
  have hai : ContDiffAt ℝ ∞ (fun u ↦ bas.repr (a u) i) u₀ :=
    (LinearMap.toContinuousLinearMap (bas.coord i)).contDiff.contDiffAt.comp u₀ ha
  have hbj : ContDiffAt ℝ ∞ (fun u ↦ bas.repr (b u) j) u₀ :=
    (LinearMap.toContinuousLinearMap (bas.coord j)).contDiff.contDiffAt.comp u₀ hb
  have hG : ContDiffAt ℝ ∞ (fun u ↦ S.metricInCoord q (α u) (bas i) (bas j)) u₀ :=
    ((((S.contDiffOn_metricInCoord q).clm_apply (contDiffOn_const (c := bas i))).clm_apply
      (contDiffOn_const (c := bas j))).contDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hmem)).comp u₀ hα
  exact (hai.mul hbj).mul hG

omit [FiniteDimensional ℝ E] in
private lemma hasMFDerivAt_extChartAt_symm_center [I.Boundaryless] (y : M) :
    HasMFDerivAt 𝓘(ℝ, E) I (extChartAt I y).symm (extChartAt I y y)
      ((trivializationAt E (TangentSpace I) y).symmL ℝ y) := by
  let φ := extChartAt I y
  let e := trivializationAt E (TangentSpace I) y
  have hsrc : y ∈ (chartAt H y).source := mem_chart_source H y
  have hbase : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
  have h1 : HasMFDerivAt 𝓘(ℝ, E) I φ.symm (φ y) (mfderiv 𝓘(ℝ, E) I φ.symm (φ y)) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := y)).contMDiffAt
      ((isOpen_extChartAt_target (I := I) y).mem_nhds (mem_extChartAt_target (I :=
        I) y))).mdifferentiableAt
      (by simp) |>.hasMFDerivAt
  have hφ_md : HasMFDerivAt I 𝓘(ℝ, E) φ y (e.continuousLinearMapAt ℝ y) := by
    refine (hasMFDerivAt_extChartAt (I := I) hsrc).congr_mfderiv ?_
    ext z
    rw [mfderiv_chartAt_eq_tangentCoordChange hsrc,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc]
  have hcomp := (by rwa [extChartAt_to_inv (I := I) y] : HasMFDerivAt I 𝓘(ℝ, E) φ (φ.symm (φ y))
    (e.continuousLinearMapAt ℝ y)).comp (φ y) h1
  have hid : id =ᶠ[𝓝 (φ y)] (φ ∘ φ.symm) :=
    Filter.eventually_of_mem ((isOpen_extChartAt_target (I := I) y).mem_nhds
      (mem_extChartAt_target (I := I) y)) fun z hz ↦ (φ.right_inv hz).symm
  have hEq : (e.continuousLinearMapAt ℝ y).comp (mfderiv 𝓘(ℝ, E) I φ.symm (φ y)) =
      ContinuousLinearMap.id ℝ E :=
    (hcomp.congr_of_eventuallyEq hid).mfderiv.symm.trans (hasMFDerivAt_id (I :=
      𝓘(ℝ, E)) (φ y)).mfderiv
  refine h1.congr_mfderiv ?_
  ext z
  have hsym_id : ∀ v : TangentSpace I y, e.symmL ℝ y (e.continuousLinearMapAt ℝ y v) = v :=
    fun v ↦ by
    rw [Trivialization.symmL_apply e hbase, e.continuousLinearMapAt_apply_of_mem ℝ hbase]
    exact e.symm_apply_apply_mk hbase v
  have hz := congrArg (fun L : E →L[ℝ] E ↦ L z) hEq
  have h2 := congrArg (e.symmL ℝ y) hz
  change e.symmL ℝ y (e.continuousLinearMapAt ℝ y (mfderiv 𝓘(ℝ, E) I φ.symm (φ y) z)) =
    e.symmL ℝ y z at h2
  exact (hsym_id _).symm.trans h2

/-! ### Local smooth future null normal frame and shape operator -/

/-- **Local smooth future null normal variation around a point of a spacelike 2-surface.**
Given a boundaryless 2-manifold `N`, a spacelike immersion `ι : N → M`, a point `y₀ ∈ N`, a future
null normal `k₀ ∈ T_{ι y₀} M` with normal extension `K`, and an induced orthonormal pair `(e₁, e₂)`
at `y₀`, constructs `ρ > 0`, a smooth lift `ν : ℝ × ℝ → TangentBundle I M` over the local chart
parametrization `F`, an opposite null normal `l₀ ∈ T_{ι y₀} M`, and a 2×2 matrix `B₀` such that:
1. `F` is smooth on `ball 0 ρ` with `ι (F u) ∈ (chartAt H (ι y₀)).source`;
2. `ν` is smooth on `ball 0 ρ` with `ν (0, 0) = ⟨ι y₀, k₀⟩`, `(ν u).proj = ι (F u)`, and
   `(ν u).snd` is future null and normal to `ι` at `F u`;
3. `l₀` is null with `g(k₀, l₀) = -1` and `g(dι e₁, l₀) = g(dι e₂, l₀) = 0`;
4. `B₀` is symmetric (`B₀ᵀ = B₀`), has trace `S.expansionOnPair I' ι y₀ K e₁ e₂`, and agrees with
   the coordinate covariant derivative `g(D_{e_j} ν, dι e_i)` at `(0, 0)`. -/
theorem exists_local_null_normal_variation [T2Space M] [I.Boundaryless]
    {S : Spacetime I M}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (hdimN : Module.finrank ℝ E' = 2)
    {ι : N → M} (hι : S.IsSpacelikeImmersion I' ι)
    {y₀ : N} {k₀ : TangentSpace I (ι y₀)}
    (hk₀_null : S.IsFutureNull (ι y₀) k₀) (hk₀_norm : S.IsNormalAt I' ι y₀ k₀)
    {K : (x : M) → TangentSpace I x} (hK : S.IsNormalExtension I' ι y₀ k₀ K)
    {e₁ e₂ : TangentSpace I' y₀} (hpair : S.IsInducedOrthonormalPair I' ι y₀ e₁ e₂) :
    let q₀ := ι y₀
    let φ' := extChartAt I' y₀
    let e' := trivializationAt E' (TangentSpace I') y₀
    let φ := extChartAt I q₀
    let e := trivializationAt E (TangentSpace I) q₀
    let F : ℝ × ℝ → N := fun u ↦ φ'.symm (φ' y₀ + u.1 • e'.continuousLinearMapAt ℝ y₀ e₁ +
      u.2 • e'.continuousLinearMapAt ℝ y₀ e₂)
    ∃ (ρ : ℝ) (ν : ℝ × ℝ → TangentBundle I M) (l₀ : TangentSpace I q₀)
      (B₀ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < ρ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I' ∞ F (Metric.ball (0 : ℝ × ℝ) ρ) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ ν (Metric.ball (0 : ℝ × ℝ) ρ) ∧
      (∀ u ∈ Metric.ball (0 : ℝ × ℝ) ρ, ι (F u) ∈ (chartAt H q₀).source) ∧
      ν (0, 0) = ⟨q₀, k₀⟩ ∧
      (∀ u ∈ Metric.ball (0 : ℝ × ℝ) ρ, (ν u).proj = ι (F u)) ∧
      (∀ u ∈ Metric.ball (0 : ℝ × ℝ) ρ, S.IsFutureNull (ν u).proj (ν u).snd) ∧
      (∀ u ∈ Metric.ball (0 : ℝ × ℝ) ρ, ∀ h : (ν u).proj = ι (F u),
        S.IsNormalAt I' ι (F u) (h ▸ (ν u).snd)) ∧
      (S.g q₀ l₀ l₀ = 0 ∧ S.g q₀ k₀ l₀ = -1 ∧
        S.g q₀ (mfderiv I' I ι y₀ e₁) l₀ = 0 ∧ S.g q₀ (mfderiv I' I ι y₀ e₂) l₀ = 0) ∧
      B₀ᵀ = B₀ ∧
      B₀.trace = S.expansionOnPair I' ι y₀ K e₁ e₂ ∧
      ∀ (i j : Fin 2),
        let ev : Fin 2 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), (0, 1)]
        let νc : ℝ × ℝ → E := fun u ↦ e.continuousLinearMapAt ℝ (ν u).proj (ν u).snd
        let Gc : ℝ × ℝ → E := fun u ↦ φ (ι (F u))
        B₀ i j = S.metricInCoord q₀ (φ q₀)
          (fderiv ℝ νc (0, 0) (ev j) +
            S.christoffel q₀ (φ q₀) (fderiv ℝ Gc (0, 0) (ev j)) (νc (0, 0)))
          (fderiv ℝ Gc (0, 0) (ev i)) := by
  intro q₀ φ' e' φ e F
  set e₁' : E' := e'.continuousLinearMapAt ℝ y₀ e₁
  set e₂' : E' := e'.continuousLinearMapAt ℝ y₀ e₂
  have hq₀_src : q₀ ∈ (chartAt H q₀).source := mem_chart_source H q₀
  have hq₀_base : q₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q₀
  have hy₀_src : y₀ ∈ (chartAt H' y₀).source := mem_chart_source H' y₀
  have hy₀_base : y₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  have hinv_e (ξ : TangentSpace I q₀) : e.symmL ℝ q₀ (e.continuousLinearMapAt ℝ q₀ ξ) = ξ := by
    rw [Trivialization.symmL_apply e hq₀_base, e.continuousLinearMapAt_apply_of_mem ℝ hq₀_base]
    exact e.symm_apply_apply_mk hq₀_base ξ
  have hinv_e' (ξ : TangentSpace I' y₀) : e'.symmL ℝ y₀ (e'.continuousLinearMapAt ℝ y₀ ξ) = ξ := by
    rw [Trivialization.symmL_apply e' hy₀_base, e'.continuousLinearMapAt_apply_of_mem ℝ hy₀_base]
    exact e'.symm_apply_apply_mk hy₀_base ξ
  have hF0 : F (0, 0) = y₀ := by
    dsimp only [F]; rw [zero_smul, zero_smul, add_zero, add_zero, extChartAt_to_inv (I := I') y₀]
  -- Step 1: Smoothness of `F` and `Gc := φ ∘ ι ∘ F` on a neighborhood of `(0, 0)`.
  let L_aff : ℝ × ℝ → E' := fun u ↦ φ' y₀ + u.1 • e₁' + u.2 • e₂'
  have hL_sm : ContDiff ℝ ∞ L_aff :=
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)
  have hL_0 : L_aff (0, 0) = φ' y₀ := by simp [L_aff]
  have hopen_pre : IsOpen {u : ℝ × ℝ | L_aff u ∈ φ'.target} :=
    (isOpen_extChartAt_target (I := I') y₀).preimage hL_sm.continuous
  have hF_on_pre : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I' ∞ F {u : ℝ × ℝ | L_aff u ∈ φ'.target} :=
    (contMDiffOn_extChartAt_symm (I := I') (n := ∞) (x := y₀)).comp hL_sm.contMDiff.contMDiffOn
      (fun _ hu ↦ hu)
  have hF_at_of : ∀ {u : ℝ × ℝ}, L_aff u ∈ φ'.target → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I' ∞ F u :=
    fun hu ↦ hF_on_pre.contMDiffAt (hopen_pre.mem_nhds hu)
  have hιF_at_of : ∀ {u : ℝ × ℝ}, L_aff u ∈ φ'.target → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun w ↦
    ι (F w)) u :=
    fun {u} hu ↦ (hι.1 (F u)).comp u (hF_at_of hu)
  have h0_pre : L_aff (0, 0) ∈ φ'.target := by rw [hL_0]; exact mem_extChartAt_target (I := I') y₀
  have hF_at : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I' ∞ F (0, 0) := hF_at_of h0_pre
  have hιF_at : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun u ↦ ι (F u)) (0, 0) := hιF_at_of h0_pre
  let Gc : ℝ × ℝ → E := fun u ↦ φ (ι (F u))
  have hGc0 : Gc (0, 0) = φ q₀ := by dsimp [Gc]; rw [hF0]
  have hGc_at_of : ∀ {u : ℝ × ℝ}, L_aff u ∈ φ'.target → ι (F u) ∈ (chartAt H q₀).source →
      ContDiffAt ℝ ∞ Gc u := fun {u} hu hsrc ↦
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' hsrc).comp u (hιF_at_of hu))
  have hGc_at : ContDiffAt ℝ ∞ Gc (0, 0) := hGc_at_of h0_pre (by rwa [hF0])
  let X₀ : ℝ × ℝ → E := fun u ↦ fderiv ℝ Gc u (1, 0)
  let X₁ : ℝ × ℝ → E := fun u ↦ fderiv ℝ Gc u (0, 1)
  have hX₀_at_of : ∀ {u : ℝ × ℝ}, L_aff u ∈ φ'.target → ι (F u) ∈ (chartAt H q₀).source →
      ContDiffAt ℝ ∞ X₀ u := fun hu hsrc ↦
    (ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).contDiff.contDiffAt.comp _
      ((hGc_at_of hu hsrc).fderiv_right (m := ∞) (by simp))
  have hX₁_at_of : ∀ {u : ℝ × ℝ}, L_aff u ∈ φ'.target → ι (F u) ∈ (chartAt H q₀).source →
      ContDiffAt ℝ ∞ X₁ u := fun hu hsrc ↦
    (ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).contDiff.contDiffAt.comp _
      ((hGc_at_of hu hsrc).fderiv_right (m := ∞) (by simp))
  -- Identify `X₀ (0, 0) = e (dι e₁)` and `X₁ (0, 0) = e (dι e₂)`.
  have hF_mf : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I' F (0, 0)
      ((e'.symmL ℝ y₀).comp (fderiv ℝ L_aff (0, 0))) := by
    have h1 := hasMFDerivAt_extChartAt_symm_center (I := I') y₀
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E') L_aff (0, 0) (fderiv ℝ L_aff (0, 0)) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr (hL_sm.differentiable (by simp) (0, 0)).hasFDerivAt
    exact (hL_0.symm ▸ h1).comp (0, 0) h2
  have hL_fderiv : HasFDerivAt L_aff
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₁' +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₂') ((0 : ℝ), (0 : ℝ)) := by
    have h1 : HasFDerivAt (fun u : ℝ × ℝ ↦ φ' y₀ + u.1 • e₁')
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₁') ((0 : ℝ), (0 : ℝ)) :=
      ((hasFDerivAt_const (𝕜 := ℝ) (φ' y₀) ((0 : ℝ), (0 : ℝ))).add
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p :=
          ((0 : ℝ), (0 : ℝ)))).smul_const e₁')).congr_fderiv
        (zero_add _)
    have h2 : HasFDerivAt (fun u : ℝ × ℝ ↦ u.2 • e₂')
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₂') ((0 : ℝ), (0 : ℝ)) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).smul_const e₂'
    exact h1.add h2
  have hL_fd1 : fderiv ℝ L_aff (0, 0) (1, 0) = e₁' := by rw [hL_fderiv.fderiv]; simp
  have hL_fd2 : fderiv ℝ L_aff (0, 0) (0, 1) = e₂' := by rw [hL_fderiv.fderiv]; simp
  have hGc_mf : HasFDerivAt Gc
      (((e.continuousLinearMapAt ℝ q₀).comp (mfderiv I' I ι y₀)).comp
        ((e'.symmL ℝ y₀).comp (fderiv ℝ L_aff (0, 0)))) (0, 0) := by
    have hφ_md : HasMFDerivAt I 𝓘(ℝ, E) φ q₀ (e.continuousLinearMapAt ℝ q₀) := by
      refine (hasMFDerivAt_extChartAt (I := I) hq₀_src).congr_mfderiv ?_
      ext z
      rw [mfderiv_chartAt_eq_tangentCoordChange hq₀_src,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq₀_src]
    have hι_md : HasMFDerivAt I' I ι y₀ (mfderiv I' I ι y₀) :=
      (hι.1 y₀).mdifferentiableAt (by simp) |>.hasMFDerivAt
    have hcomp := ((by rwa [hF0] : HasMFDerivAt I 𝓘(ℝ, E) φ (ι (F (0, 0)))
      (e.continuousLinearMapAt ℝ q₀)).comp (0, 0)
      ((by rwa [hF0] : HasMFDerivAt I' I ι (F (0, 0)) (mfderiv I' I ι y₀)).comp (0, 0) hF_mf))
    exact hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  have hX₀_0 : X₀ (0, 0) = e.continuousLinearMapAt ℝ q₀ (mfderiv I' I ι y₀ e₁) := by
    dsimp only [X₀]; rw [hGc_mf.fderiv];
    simp only [ContinuousLinearMap.comp_apply, hL_fd1, e₁', hinv_e']
  have hX₁_0 : X₁ (0, 0) = e.continuousLinearMapAt ℝ q₀ (mfderiv I' I ι y₀ e₂) := by
    dsimp only [X₁]; rw [hGc_mf.fderiv];
    simp only [ContinuousLinearMap.comp_apply, hL_fd2, e₂', hinv_e']
  -- Step 2: Metric bilinearity helpers for `Gm u a b := S.metricInCoord q₀ (Gc u) a b` (no
  -- unfolding).
  let Gm (u : ℝ × ℝ) (a b : E) : ℝ := S.metricInCoord q₀ (Gc u) a b
  have hGm_symm (u a b) : Gm u a b = Gm u b a := S.metricInCoord_symm q₀ (Gc u) a b
  have hGm_addL (u a₁ a₂ b) : Gm u (a₁ + a₂) b = Gm u a₁ b + Gm u a₂ b := by
    dsimp only [Gm]; rw [map_add, add_apply]
  have hGm_addR (u a b₁ b₂) : Gm u a (b₁ + b₂) = Gm u a b₁ + Gm u a b₂ := by
    dsimp only [Gm]; rw [map_add]
  have hGm_subL (u a₁ a₂ b) : Gm u (a₁ - a₂) b = Gm u a₁ b - Gm u a₂ b := by
    dsimp only [Gm]; rw [map_sub, sub_apply]
  have hGm_subR (u a b₁ b₂) : Gm u a (b₁ - b₂) = Gm u a b₁ - Gm u a b₂ := by
    dsimp only [Gm]; rw [map_sub]
  have hGm_smulL (u r a b) : Gm u (r • a) b = r * Gm u a b := by
    dsimp only [Gm]; rw [map_smul, smul_apply, smul_eq_mul]
  have hGm_smulR (u r a b) : Gm u a (r • b) = r * Gm u a b := by
    dsimp only [Gm]; rw [map_smul, smul_eq_mul]
  have hGm0 (a b : E) : Gm (0, 0) a b = S.g q₀ (e.symmL ℝ q₀ a) (e.symmL ℝ q₀ b) := by
    dsimp only [Gm]; rw [hGc0, S.metricInCoord_apply, extChartAt_to_inv q₀]
  have hGm0_e (a b : TangentSpace I q₀) :
      Gm (0, 0) (e.continuousLinearMapAt ℝ q₀ a) (e.continuousLinearMapAt ℝ q₀ b) = S.g q₀ a b := by
    rw [hGm0, hinv_e, hinv_e]
  -- Smooth `Tc u := e (S.timeOrientation (ι (F u)))`.
  let Tc : ℝ × ℝ → E := fun u ↦ e.continuousLinearMapAt ℝ (ι (F u)) (S.timeOrientation (ι (F u)))
  have hTc_at_of : ∀ {u : ℝ × ℝ}, L_aff u ∈ φ'.target → ι (F u) ∈ (chartAt H q₀).source →
      ContDiffAt ℝ ∞ Tc u := by
    intro u hu hsrc
    have hbase_u : ι (F u) ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc
    let e_u := trivializationAt E (TangentSpace I) (ι (F u))
    have hT_bun : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
        (fun w ↦ (⟨ι (F w), S.timeOrientation (ι (F w))⟩ : TangentBundle I M)) u :=
      (S.timeOrientation_contMDiff (ι (F u))).comp u (hιF_at_of hu)
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞
        (fun w ↦ (e_u ⟨ι (F w), S.timeOrientation (ι (F w))⟩).2) u :=
      (contMDiffAt_totalSpace_iff.mp hT_bun).2
    have hcc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
        (fun b : M ↦ (e_u.coordChangeL ℝ e b : E →L[ℝ] E)) (ι (F u)) :=
      contMDiffAt_coordChangeL (FiberBundle.mem_baseSet_trivializationAt' (ι (F u))) hbase_u
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞
        (fun w ↦ (e_u.coordChangeL ℝ e (ι (F w)) : E →L[ℝ] E)
          (e_u ⟨ι (F w), S.timeOrientation (ι (F w))⟩).2) u :=
      (hcc.comp u (hιF_at_of hu)).clm_apply h1
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Tc u := by
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(hιF_at_of hu).continuousAt.eventually
        ((e_u.open_baseSet.inter e.open_baseSet).mem_nhds
          ⟨FiberBundle.mem_baseSet_trivializationAt' (ι (F u)), hbase_u⟩)] with w hw
      have hsrc_w : (⟨ι (F w), S.timeOrientation (ι (F w))⟩ : TangentBundle I M) ∈ e_u.source := by
        rw [e_u.source_eq]; exact hw.1
      have hcc_eq :=
        e_u.coordChangeL_apply' (R := ℝ) e hw (e_u ⟨ι (F w), S.timeOrientation (ι (F w))⟩).2
      have hsnd := e_u.coordChange_apply_snd e hsrc_w
      have hproj : (e_u ⟨ι (F w), S.timeOrientation (ι (F w))⟩).1 = ι (F w) :=
        e_u.coe_fst hsrc_w
      dsimp only [Tc]
      rw [e.continuousLinearMapAt_apply_of_mem ℝ hw.2, ← hsnd, ← hproj]
      exact hcc_eq.symm
    exact contMDiffAt_iff_contDiffAt.mp h3
  have hTc_0 : Tc (0, 0) = e.continuousLinearMapAt ℝ q₀ (S.timeOrientation q₀) := by
    dsimp only [Tc]; rw [hF0]
  set k₀c : E := e.continuousLinearMapAt ℝ q₀ k₀
  -- (a) Gram-Schmidt definitions (pure algebraic formulas in `E`):
  let s₀ : ℝ × ℝ → ℝ := fun u ↦ Gm u (X₀ u) (X₀ u)
  let U₀ : ℝ × ℝ → E := fun u ↦ (Real.sqrt (s₀ u))⁻¹ • X₀ u
  let Y₁ : ℝ × ℝ → E := fun u ↦ X₁ u - Gm u (X₁ u) (U₀ u) • U₀ u
  let s₁ : ℝ × ℝ → ℝ := fun u ↦ Gm u (Y₁ u) (Y₁ u)
  let U₁ : ℝ × ℝ → E := fun u ↦ (Real.sqrt (s₁ u))⁻¹ • Y₁ u
  let Tperp : ℝ × ℝ → E := fun u ↦
    Tc u - Gm u (Tc u) (U₀ u) • U₀ u - Gm u (Tc u) (U₁ u) • U₁ u
  let sT : ℝ × ℝ → ℝ := fun u ↦ -Gm u (Tperp u) (Tperp u)
  let N₀ : ℝ × ℝ → E := fun u ↦ (Real.sqrt (sT u))⁻¹ • Tperp u
  set c₀ : ℝ := -Gm (0, 0) k₀c (N₀ (0, 0))
  let W : ℝ × ℝ → E := fun u ↦
    k₀c - Gm u k₀c (U₀ u) • U₀ u - Gm u k₀c (U₁ u) • U₁ u + Gm u k₀c (N₀ u) • N₀ u
  let sW : ℝ × ℝ → ℝ := fun u ↦ Gm u (W u) (W u)
  let N₃ : ℝ × ℝ → E := fun u ↦ (Real.sqrt (sW u))⁻¹ • W u
  let νc : ℝ × ℝ → E := fun u ↦ c₀ • (N₀ u + N₃ u)
  -- Values at `(0, 0)`:
  have hs₀_0 : s₀ (0, 0) = 1 := by dsimp [s₀]; rw [hX₀_0, hGm0_e]; exact hpair.1
  have hU₀_0 : U₀ (0, 0) = X₀ (0, 0) := by simp [U₀, hs₀_0]
  have hY₁_0 : Y₁ (0, 0) = X₁ (0, 0) := by
    dsimp [Y₁]; rw [hU₀_0, hX₁_0, hX₀_0, hGm0_e, S.symm, hpair.2.2, zero_smul, sub_zero]
  have hs₁_0 : s₁ (0, 0) = 1 := by dsimp [s₁]; rw [hY₁_0, hX₁_0, hGm0_e]; exact hpair.2.1
  have hU₁_0 : U₁ (0, 0) = X₁ (0, 0) := by simp [U₁, hs₁_0, hY₁_0]
  have hU00_0 : Gm (0, 0) (U₀ (0, 0)) (U₀ (0, 0)) = 1 := by rw [hU₀_0, hX₀_0, hGm0_e]; exact hpair.1
  have hU11_0 : Gm (0, 0) (U₁ (0, 0)) (U₁ (0, 0)) = 1 := by
    rw [hU₁_0, hX₁_0, hGm0_e]; exact hpair.2.1
  have hU01_0 : Gm (0, 0) (U₀ (0, 0)) (U₁ (0, 0)) = 0 := by
    rw [hU₀_0, hU₁_0, hX₀_0, hX₁_0, hGm0_e]; exact hpair.2.2
  have hU10_0 : Gm (0, 0) (U₁ (0, 0)) (U₀ (0, 0)) = 0 := by rw [hGm_symm]; exact hU01_0
  have hTpTp_0 : Gm (0, 0) (Tperp (0, 0)) (Tperp (0, 0)) =
      Gm (0, 0) (Tc (0, 0)) (Tc (0, 0)) -
        (Gm (0, 0) (Tc (0, 0)) (U₀ (0, 0))) ^ 2 -
        (Gm (0, 0) (Tc (0, 0)) (U₁ (0, 0))) ^ 2 := by
    dsimp only [Tperp]
    simp only [hGm_subL, hGm_subR, hGm_smulL, hGm_smulR, hU00_0, hU11_0, hU01_0, hU10_0,
      hGm_symm (0, 0) (U₀ (0, 0)) (Tc (0, 0)), hGm_symm (0, 0) (U₁ (0, 0)) (Tc (0, 0))]
    ring
  have hsT_0_pos : 0 < sT (0, 0) := by
    have hTT : Gm (0, 0) (Tc (0, 0)) (Tc (0, 0)) < 0 := by
      rw [hTc_0, hGm0_e]; exact S.timeOrientation_timelike q₀
    dsimp only [sT]; rw [hTpTp_0]
    nlinarith [sq_nonneg (Gm (0, 0) (Tc (0, 0)) (U₀ (0, 0))),
      sq_nonneg (Gm (0, 0) (Tc (0, 0)) (U₁ (0, 0)))]
  have hN00_0 : Gm (0, 0) (N₀ (0, 0)) (N₀ (0, 0)) = -1 := by
    dsimp only [N₀]
    rw [hGm_smulL, hGm_smulR]
    have h1 : Gm (0, 0) (Tperp (0, 0)) (Tperp (0, 0)) = -sT (0, 0) := by dsimp [sT]; ring
    rw [h1, mul_neg, mul_neg, inv_sqrt_mul_inv_sqrt_mul hsT_0_pos]
  have hN₀_0_timelike : S.IsFutureTimelike q₀ (e.symmL ℝ q₀ (N₀ (0, 0))) := by
    have hrt : 0 < Real.sqrt (sT (0, 0)) := Real.sqrt_pos.mpr hsT_0_pos
    have hTpT_0 : Gm (0, 0) (Tperp (0, 0)) (Tc (0, 0)) = -sT (0, 0) := by
      dsimp only [sT]; rw [hTpTp_0]
      dsimp only [Tperp]
      simp only [hGm_subL, hGm_smulL, hGm_symm (0, 0) (U₀ (0, 0)) (Tc (0, 0)),
        hGm_symm (0, 0) (U₁ (0, 0)) (Tc (0, 0))]
      ring
    refine ⟨?_, ?_⟩
    · change S.g q₀ (e.symmL ℝ q₀ (N₀ (0, 0))) (e.symmL ℝ q₀ (N₀ (0, 0))) < 0
      rw [← hGm0, hN00_0]; norm_num
    · rw [← hinv_e (S.timeOrientation q₀), ← hTc_0, ← hGm0]
      dsimp only [N₀]; rw [hGm_smulL, hTpT_0]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hrt) (neg_lt_zero.mpr hsT_0_pos)
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    rw [hGm0, show e.symmL ℝ q₀ k₀c = k₀ from hinv_e k₀, S.symm]
    exact neg_pos.mpr
      (S.g_futureTimelike_futureCausal_neg hN₀_0_timelike (hk₀_null.isFutureCausal S))
  have hW_0 : W (0, 0) = k₀c - c₀ • N₀ (0, 0) := by
    dsimp only [W, c₀]
    have hkU0 : Gm (0, 0) k₀c (U₀ (0, 0)) = 0 := by rw [hU₀_0, hX₀_0, hGm0_e]; exact hk₀_norm e₁
    have hkU1 : Gm (0, 0) k₀c (U₁ (0, 0)) = 0 := by rw [hU₁_0, hX₁_0, hGm0_e]; exact hk₀_norm e₂
    rw [hkU0, hkU1, zero_smul, zero_smul, sub_zero, sub_zero, neg_smul, sub_neg_eq_add]
  have hsW_0 : sW (0, 0) = c₀ ^ 2 := by
    dsimp only [sW]; rw [hW_0]
    have hkk : Gm (0, 0) k₀c k₀c = 0 := by rw [hGm0_e]; exact hk₀_null.1.2
    have hkN : Gm (0, 0) k₀c (N₀ (0, 0)) = -c₀ := by dsimp [c₀]; ring
    simp only [hGm_subL, hGm_subR, hGm_smulL, hGm_smulR, hGm_symm (0, 0) (N₀ (0, 0)) k₀c,
      hkk, hN00_0, hkN]
    ring
  have hsW_0_pos : 0 < sW (0, 0) := by rw [hsW_0]; exact sq_pos_of_pos hc₀_pos
  have hνc_0 : νc (0, 0) = k₀c := by
    dsimp only [νc, N₃]
    rw [hsW_0, Real.sqrt_sq hc₀_pos.le, hW_0, smul_add, smul_smul c₀ c₀⁻¹,
      mul_inv_cancel₀ hc₀_pos.ne', one_smul]
    abel
  -- Step 3: Smoothness of all Gram-Schmidt functions at ANY `u` with positivity.
  have hνc_at_of : ∀ {u : ℝ × ℝ}, L_aff u ∈ φ'.target → ι (F u) ∈ (chartAt H q₀).source →
      0 < s₀ u → 0 < s₁ u → 0 < sT u → 0 < sW u → ContDiffAt ℝ ∞ νc u := by
    intro u hu hsrc hs0 hs1 hsT hsW
    have hG := hGc_at_of hu hsrc
    have hGt : Gc u ∈ φ.target := φ.map_source (by simpa [φ, extChartAt_source] using hsrc)
    have hX0 := hX₀_at_of hu hsrc
    have hX1 := hX₁_at_of hu hsrc
    have hT := hTc_at_of hu hsrc
    have hs0_sm : ContDiffAt ℝ ∞ s₀ u := contDiffAt_metricInCoord_apply hG hX0 hX0 hGt
    have hU0 : ContDiffAt ℝ ∞ U₀ u :=
      (((contDiffAt_sqrt_pos hs0).comp u hs0_sm).inv (Real.sqrt_pos.mpr hs0).ne').smul hX0
    have hY1 : ContDiffAt ℝ ∞ Y₁ u :=
      hX1.sub ((contDiffAt_metricInCoord_apply hG hX1 hU0 hGt).smul hU0)
    have hs1_sm : ContDiffAt ℝ ∞ s₁ u := contDiffAt_metricInCoord_apply hG hY1 hY1 hGt
    have hU1 : ContDiffAt ℝ ∞ U₁ u :=
      (((contDiffAt_sqrt_pos hs1).comp u hs1_sm).inv (Real.sqrt_pos.mpr hs1).ne').smul hY1
    have hTp : ContDiffAt ℝ ∞ Tperp u :=
      (hT.sub ((contDiffAt_metricInCoord_apply hG hT hU0 hGt).smul hU0)).sub
        ((contDiffAt_metricInCoord_apply hG hT hU1 hGt).smul hU1)
    have hsT_sm : ContDiffAt ℝ ∞ sT u := (contDiffAt_metricInCoord_apply hG hTp hTp hGt).neg
    have hN0 : ContDiffAt ℝ ∞ N₀ u :=
      (((contDiffAt_sqrt_pos hsT).comp u hsT_sm).inv (Real.sqrt_pos.mpr hsT).ne').smul hTp
    have hW : ContDiffAt ℝ ∞ W u :=
      ((contDiffAt_const.sub
        ((contDiffAt_metricInCoord_apply hG contDiffAt_const hU0 hGt).smul hU0)).sub
        ((contDiffAt_metricInCoord_apply hG contDiffAt_const hU1 hGt).smul hU1)).add
        ((contDiffAt_metricInCoord_apply hG contDiffAt_const hN0 hGt).smul hN0)
    have hsW_sm : ContDiffAt ℝ ∞ sW u := contDiffAt_metricInCoord_apply hG hW hW hGt
    have hN3 : ContDiffAt ℝ ∞ N₃ u :=
      (((contDiffAt_sqrt_pos hsW).comp u hsW_sm).inv (Real.sqrt_pos.mpr hsW).ne').smul hW
    exact contDiffAt_const.smul (hN0.add hN3)
  have hνc_at0 : ContDiffAt ℝ ∞ νc (0, 0) :=
    hνc_at_of h0_pre (by rwa [hF0]) (by rw [hs₀_0]; norm_num) (by rw [hs₁_0]; norm_num)
      hsT_0_pos hsW_0_pos
  -- Continuity of `s₀, s₁, sT, sW` at `(0, 0)`.
  have hs_cont0 : ContinuousAt s₀ (0, 0) ∧ ContinuousAt s₁ (0, 0) ∧
      ContinuousAt sT (0, 0) ∧ ContinuousAt sW (0, 0) := by
    have hGt : Gc (0, 0) ∈ φ.target := by rw [hGc0]; exact mem_extChartAt_target q₀
    have hX0 := hX₀_at_of h0_pre (by rwa [hF0])
    have hX1 := hX₁_at_of h0_pre (by rwa [hF0])
    have hT := hTc_at_of h0_pre (by rwa [hF0])
    have hs0_sm : ContDiffAt ℝ ∞ s₀ (0, 0) := contDiffAt_metricInCoord_apply hGc_at hX0 hX0 hGt
    have hU0 : ContDiffAt ℝ ∞ U₀ (0, 0) :=
      (((contDiffAt_sqrt_pos (by rw [hs₀_0]; norm_num)).comp (0, 0) hs0_sm).inv
        (by change Real.sqrt (s₀ (0, 0)) ≠ 0; rw [hs₀_0]; norm_num)).smul hX0
    have hY1 : ContDiffAt ℝ ∞ Y₁ (0, 0) :=
      hX1.sub ((contDiffAt_metricInCoord_apply hGc_at hX1 hU0 hGt).smul hU0)
    have hs1_sm : ContDiffAt ℝ ∞ s₁ (0, 0) := contDiffAt_metricInCoord_apply hGc_at hY1 hY1 hGt
    have hU1 : ContDiffAt ℝ ∞ U₁ (0, 0) :=
      (((contDiffAt_sqrt_pos (by rw [hs₁_0]; norm_num)).comp (0, 0) hs1_sm).inv
        (by change Real.sqrt (s₁ (0, 0)) ≠ 0; rw [hs₁_0]; norm_num)).smul hY1
    have hTp : ContDiffAt ℝ ∞ Tperp (0, 0) :=
      (hT.sub ((contDiffAt_metricInCoord_apply hGc_at hT hU0 hGt).smul hU0)).sub
        ((contDiffAt_metricInCoord_apply hGc_at hT hU1 hGt).smul hU1)
    have hsT_sm : ContDiffAt ℝ ∞ sT (0, 0) :=
      (contDiffAt_metricInCoord_apply hGc_at hTp hTp hGt).neg
    have hN0 : ContDiffAt ℝ ∞ N₀ (0, 0) :=
      (((contDiffAt_sqrt_pos hsT_0_pos).comp (0, 0) hsT_sm).inv
        (Real.sqrt_pos.mpr hsT_0_pos).ne').smul hTp
    have hW : ContDiffAt ℝ ∞ W (0, 0) :=
      ((contDiffAt_const.sub
        ((contDiffAt_metricInCoord_apply hGc_at contDiffAt_const hU0 hGt).smul hU0)).sub
        ((contDiffAt_metricInCoord_apply hGc_at contDiffAt_const hU1 hGt).smul hU1)).add
        ((contDiffAt_metricInCoord_apply hGc_at contDiffAt_const hN0 hGt).smul hN0)
    have hsW_sm : ContDiffAt ℝ ∞ sW (0, 0) := contDiffAt_metricInCoord_apply hGc_at hW hW hGt
    exact ⟨hs0_sm.continuousAt, hs1_sm.continuousAt, hsT_sm.continuousAt, hsW_sm.continuousAt⟩
  -- Pick ball `ball (0 : ℝ × ℝ) ρ` where all openness & positivity conditions hold.
  let ν : ℝ × ℝ → TangentBundle I M := fun u ↦ ⟨ι (F u), e.symmL ℝ (ι (F u)) (νc u)⟩
  let l₀c : E := (2 * c₀)⁻¹ • (N₀ (0, 0) - N₃ (0, 0))
  let l₀ : TangentSpace I q₀ := e.symmL ℝ q₀ l₀c
  have hopen_good :
      {u : ℝ × ℝ | L_aff u ∈ φ'.target ∧ ι (F u) ∈ (chartAt H q₀).source ∧
        0 < s₀ u ∧ 0 < s₁ u ∧ 0 < sT u ∧ 0 < sW u ∧ F u ∈ (chartAt H' y₀).source} ∈
      𝓝 ((0 : ℝ), (0 : ℝ)) := by
    have h1 : {u : ℝ × ℝ | L_aff u ∈ φ'.target} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      hopen_pre.mem_nhds h0_pre
    have h2 : {u : ℝ × ℝ | ι (F u) ∈ (chartAt H q₀).source} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      hιF_at.continuousAt.eventually ((chartAt H q₀).open_source.mem_nhds
        (by change ι (F (0, 0)) ∈ (chartAt H q₀).source; rw [hF0]; exact hq₀_src))
    have h3 : {u : ℝ × ℝ | 0 < s₀ u} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      hs_cont0.1.eventually (lt_mem_nhds (by rw [hs₀_0]; norm_num))
    have h4 : {u : ℝ × ℝ | 0 < s₁ u} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      hs_cont0.2.1.eventually (lt_mem_nhds (by rw [hs₁_0]; norm_num))
    have h5 : {u : ℝ × ℝ | 0 < sT u} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      hs_cont0.2.2.1.eventually (lt_mem_nhds hsT_0_pos)
    have h6 : {u : ℝ × ℝ | 0 < sW u} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      hs_cont0.2.2.2.eventually (lt_mem_nhds hsW_0_pos)
    have h7 : {u : ℝ × ℝ | F u ∈ (chartAt H' y₀).source} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      hF_at.continuousAt.eventually ((chartAt H' y₀).open_source.mem_nhds
        (by rw [hF0]; exact hy₀_src))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with u a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hopen_good
  -- Step 4: Pointwise Gram-Schmidt identities on `ball (0 : ℝ × ℝ) ρ` (zero unfolding of `Gm`)
  have hgram : ∀ u ∈ Metric.ball (0 : ℝ × ℝ) ρ,
      Gm u (U₀ u) (U₀ u) = 1 ∧ Gm u (U₁ u) (U₁ u) = 1 ∧ Gm u (U₀ u) (U₁ u) = 0 ∧
      Gm u (N₀ u) (N₀ u) = -1 ∧ Gm u (N₀ u) (U₀ u) = 0 ∧ Gm u (N₀ u) (U₁ u) = 0 ∧
      Gm u (N₃ u) (N₃ u) = 1 ∧ Gm u (N₃ u) (U₀ u) = 0 ∧ Gm u (N₃ u) (U₁ u) = 0 ∧
      Gm u (N₃ u) (N₀ u) = 0 ∧
      Gm u (νc u) (νc u) = 0 ∧ Gm u (νc u) (Tc u) < 0 ∧
      Gm u (νc u) (X₀ u) = 0 ∧ Gm u (νc u) (X₁ u) = 0 := by
    intro u hu
    obtain ⟨_, _, hs0, hs1, hsT, hsW, _⟩ := hρ_sub hu
    have hrt0 : 0 < Real.sqrt (s₀ u) := Real.sqrt_pos.mpr hs0
    have hrt1 : 0 < Real.sqrt (s₁ u) := Real.sqrt_pos.mpr hs1
    have hrtT : 0 < Real.sqrt (sT u) := Real.sqrt_pos.mpr hsT
    have hrtW : 0 < Real.sqrt (sW u) := Real.sqrt_pos.mpr hsW
    have hU00 : Gm u (U₀ u) (U₀ u) = 1 := by
      change Gm u ((Real.sqrt (s₀ u))⁻¹ • X₀ u) ((Real.sqrt (s₀ u))⁻¹ • X₀ u) = 1
      rw [hGm_smulL, hGm_smulR]
      exact inv_sqrt_mul_inv_sqrt_mul hs0
    have hY1U0 : Gm u (Y₁ u) (U₀ u) = 0 := by
      change Gm u (X₁ u - Gm u (X₁ u) (U₀ u) • U₀ u) (U₀ u) = 0
      rw [hGm_subL, hGm_smulL u (Gm u (X₁ u) (U₀ u)), hU00]; ring
    have hU10 : Gm u (U₁ u) (U₀ u) = 0 := by
      change Gm u ((Real.sqrt (s₁ u))⁻¹ • Y₁ u) (U₀ u) = 0
      rw [hGm_smulL u (Real.sqrt (s₁ u))⁻¹, hY1U0, mul_zero]
    have hU01 : Gm u (U₀ u) (U₁ u) = 0 := by rw [hGm_symm]; exact hU10
    have hU11 : Gm u (U₁ u) (U₁ u) = 1 := by
      change Gm u ((Real.sqrt (s₁ u))⁻¹ • Y₁ u) ((Real.sqrt (s₁ u))⁻¹ • Y₁ u) = 1
      rw [hGm_smulL, hGm_smulR]
      exact inv_sqrt_mul_inv_sqrt_mul hs1
    have hTpU0 : Gm u (Tperp u) (U₀ u) = 0 := by
      change Gm u (Tc u - Gm u (Tc u) (U₀ u) • U₀ u - Gm u (Tc u) (U₁ u) • U₁ u) (U₀ u) = 0
      rw [hGm_subL, hGm_subL, hGm_smulL u (Gm u (Tc u) (U₀ u)),
        hGm_smulL u (Gm u (Tc u) (U₁ u)), hU00, hU10]; ring
    have hTpU1 : Gm u (Tperp u) (U₁ u) = 0 := by
      change Gm u (Tc u - Gm u (Tc u) (U₀ u) • U₀ u - Gm u (Tc u) (U₁ u) • U₁ u) (U₁ u) = 0
      rw [hGm_subL, hGm_subL, hGm_smulL u (Gm u (Tc u) (U₀ u)),
        hGm_smulL u (Gm u (Tc u) (U₁ u)), hU01, hU11]; ring
    have hN00 : Gm u (N₀ u) (N₀ u) = -1 := by
      change Gm u ((Real.sqrt (sT u))⁻¹ • Tperp u) ((Real.sqrt (sT u))⁻¹ • Tperp u) = -1
      rw [hGm_smulL, hGm_smulR]
      have h1 : Gm u (Tperp u) (Tperp u) = -sT u := by dsimp [sT]; ring
      rw [h1, mul_neg, mul_neg, inv_sqrt_mul_inv_sqrt_mul hsT]
    have hN0U0 : Gm u (N₀ u) (U₀ u) = 0 := by
      change Gm u ((Real.sqrt (sT u))⁻¹ • Tperp u) (U₀ u) = 0
      rw [hGm_smulL u (Real.sqrt (sT u))⁻¹, hTpU0, mul_zero]
    have hN0U1 : Gm u (N₀ u) (U₁ u) = 0 := by
      change Gm u ((Real.sqrt (sT u))⁻¹ • Tperp u) (U₁ u) = 0
      rw [hGm_smulL u (Real.sqrt (sT u))⁻¹, hTpU1, mul_zero]
    have hWU0 : Gm u (W u) (U₀ u) = 0 := by
      change Gm u (k₀c - Gm u k₀c (U₀ u) • U₀ u - Gm u k₀c (U₁ u) • U₁ u +
        Gm u k₀c (N₀ u) • N₀ u) (U₀ u) = 0
      rw [hGm_addL, hGm_subL, hGm_subL, hGm_smulL u (Gm u k₀c (U₀ u)),
        hGm_smulL u (Gm u k₀c (U₁ u)), hGm_smulL u (Gm u k₀c (N₀ u)), hU00, hU10, hN0U0]; ring
    have hWU1 : Gm u (W u) (U₁ u) = 0 := by
      change Gm u (k₀c - Gm u k₀c (U₀ u) • U₀ u - Gm u k₀c (U₁ u) • U₁ u +
        Gm u k₀c (N₀ u) • N₀ u) (U₁ u) = 0
      rw [hGm_addL, hGm_subL, hGm_subL, hGm_smulL u (Gm u k₀c (U₀ u)),
        hGm_smulL u (Gm u k₀c (U₁ u)), hGm_smulL u (Gm u k₀c (N₀ u)), hU01, hU11, hN0U1]; ring
    have hWN0 : Gm u (W u) (N₀ u) = 0 := by
      have hU0N0 : Gm u (U₀ u) (N₀ u) = 0 := by rw [hGm_symm]; exact hN0U0
      have hU1N0 : Gm u (U₁ u) (N₀ u) = 0 := by rw [hGm_symm]; exact hN0U1
      change Gm u (k₀c - Gm u k₀c (U₀ u) • U₀ u - Gm u k₀c (U₁ u) • U₁ u +
        Gm u k₀c (N₀ u) • N₀ u) (N₀ u) = 0
      rw [hGm_addL, hGm_subL, hGm_subL, hGm_smulL u (Gm u k₀c (U₀ u)),
        hGm_smulL u (Gm u k₀c (U₁ u)), hGm_smulL u (Gm u k₀c (N₀ u)), hU0N0, hU1N0, hN00]; ring
    have hN33 : Gm u (N₃ u) (N₃ u) = 1 := by
      change Gm u ((Real.sqrt (sW u))⁻¹ • W u) ((Real.sqrt (sW u))⁻¹ • W u) = 1
      rw [hGm_smulL, hGm_smulR]
      exact inv_sqrt_mul_inv_sqrt_mul hsW
    have hN3U0 : Gm u (N₃ u) (U₀ u) = 0 := by
      change Gm u ((Real.sqrt (sW u))⁻¹ • W u) (U₀ u) = 0
      rw [hGm_smulL u (Real.sqrt (sW u))⁻¹, hWU0, mul_zero]
    have hN3U1 : Gm u (N₃ u) (U₁ u) = 0 := by
      change Gm u ((Real.sqrt (sW u))⁻¹ • W u) (U₁ u) = 0
      rw [hGm_smulL u (Real.sqrt (sW u))⁻¹, hWU1, mul_zero]
    have hN3N0 : Gm u (N₃ u) (N₀ u) = 0 := by
      change Gm u ((Real.sqrt (sW u))⁻¹ • W u) (N₀ u) = 0
      rw [hGm_smulL u (Real.sqrt (sW u))⁻¹, hWN0, mul_zero]
    have hN0N3 : Gm u (N₀ u) (N₃ u) = 0 := by rw [hGm_symm]; exact hN3N0
    have hνν : Gm u (νc u) (νc u) = 0 := by
      change Gm u (c₀ • (N₀ u + N₃ u)) (c₀ • (N₀ u + N₃ u)) = 0
      rw [hGm_smulL u c₀, hGm_smulR u c₀, hGm_addL, hGm_addR, hGm_addR, hN00, hN0N3, hN3N0, hN33];
      ring
    have hνU0 : Gm u (νc u) (U₀ u) = 0 := by
      change Gm u (c₀ • (N₀ u + N₃ u)) (U₀ u) = 0
      rw [hGm_smulL u c₀, hGm_addL, hN0U0, hN3U0]; ring
    have hνU1 : Gm u (νc u) (U₁ u) = 0 := by
      change Gm u (c₀ • (N₀ u + N₃ u)) (U₁ u) = 0
      rw [hGm_smulL u c₀, hGm_addL, hN0U1, hN3U1]; ring
    have hνX0 : Gm u (νc u) (X₀ u) = 0 := by
      have hX0_eq : X₀ u = Real.sqrt (s₀ u) • U₀ u := by
        dsimp only [U₀]; rw [smul_smul, mul_inv_cancel₀ hrt0.ne', one_smul]
      rw [hX0_eq, hGm_smulR u (Real.sqrt (s₀ u)), hνU0, mul_zero]
    have hνX1 : Gm u (νc u) (X₁ u) = 0 := by
      have hX1_eq : X₁ u = Real.sqrt (s₁ u) • U₁ u + Gm u (X₁ u) (U₀ u) • U₀ u := by
        dsimp only [U₁, Y₁]; rw [smul_smul, mul_inv_cancel₀ hrt1.ne', one_smul, sub_add_cancel]
      rw [hX1_eq, hGm_addR, hGm_smulR u (Real.sqrt (s₁ u)), hGm_smulR u (Gm u (X₁ u) (U₀ u)),
        hνU1, hνU0]; ring
    have hνT : Gm u (νc u) (Tc u) < 0 := by
      have hTc_eq : Tc u = Real.sqrt (sT u) • N₀ u + Gm u (Tc u) (U₀ u) • U₀ u +
          Gm u (Tc u) (U₁ u) • U₁ u := by
        dsimp only [N₀, Tperp]; rw [smul_smul, mul_inv_cancel₀ hrtT.ne', one_smul]; abel
      have hνN0 : Gm u (νc u) (N₀ u) = -c₀ := by
        change Gm u (c₀ • (N₀ u + N₃ u)) (N₀ u) = -c₀
        rw [hGm_smulL u c₀, hGm_addL, hN00, hN3N0]; ring
      rw [hTc_eq, hGm_addR, hGm_addR, hGm_smulR u (Real.sqrt (sT u)),
        hGm_smulR u (Gm u (Tc u) (U₀ u)), hGm_smulR u (Gm u (Tc u) (U₁ u)), hνN0, hνU0, hνU1,
        mul_zero, mul_zero, add_zero, add_zero]
      exact mul_neg_of_pos_of_neg hrtT (neg_lt_zero.mpr hc₀_pos)
    exact ⟨hU00, hU11, hU01, hN00, hN0U0, hN0U1, hN33, hN3U0, hN3U1, hN3N0,
      hνν, hνT, hνX0, hνX1⟩
  -- Step 5: Show `S.IsNormalAt I' ι (F u) (e.symmL ℝ (ι (F u)) (νc u))` on `ball 0 ρ`.
  have hnorm_all : ∀ u ∈ Metric.ball (0 : ℝ × ℝ) ρ,
      S.IsNormalAt I' ι (F u) (e.symmL ℝ (ι (F u)) (νc u)) := by
    intro u hu w
    obtain ⟨hLu_t, hsrc_u, hs0, hs1, _, _, hFu_src⟩ := hρ_sub hu
    have hbase_u : ι (F u) ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc_u
    have hinv_u (ξ : TangentSpace I (ι (F u))) :
        e.symmL ℝ (ι (F u)) (e.continuousLinearMapAt ℝ (ι (F u)) ξ) = ξ := by
      rw [Trivialization.symmL_apply e hbase_u, e.continuousLinearMapAt_apply_of_mem ℝ hbase_u]
      exact e.symm_apply_apply_mk hbase_u ξ
    have hφ_inv_u : φ.symm (Gc u) = ι (F u) :=
      φ.left_inv (by simpa [φ, extChartAt_source] using hsrc_u)
    have hφ_md : HasMFDerivAt I 𝓘(ℝ, E) φ (ι (F u)) (e.continuousLinearMapAt ℝ (ι (F u))) := by
      refine (hasMFDerivAt_extChartAt (I := I) hsrc_u).congr_mfderiv ?_
      ext z
      rw [mfderiv_chartAt_eq_tangentCoordChange hsrc_u,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc_u]
    have hι_md : HasMFDerivAt I' I ι (F u) (mfderiv I' I ι (F u)) :=
      (hι.1 (F u)).mdifferentiableAt (by simp) |>.hasMFDerivAt
    have hF_md : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I' F u (mfderiv 𝓘(ℝ, ℝ × ℝ) I' F u) :=
      ((hF_at_of hLu_t).mdifferentiableAt (by simp)).hasMFDerivAt
    have hGc_mf_eq : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) Gc u =
        (e.continuousLinearMapAt ℝ (ι (F u))).comp
          ((mfderiv I' I ι (F u)).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I' F u)) :=
      (hφ_md.comp u (hι_md.comp u hF_md)).mfderiv
    have hX_eq (v : ℝ × ℝ) :
        fderiv ℝ Gc u v = e.continuousLinearMapAt ℝ (ι (F u))
          (mfderiv I' I ι (F u) (mfderiv 𝓘(ℝ, ℝ × ℝ) I' F u v)) := by
      rw [mfderiv_eq_fderiv] at hGc_mf_eq
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] E ↦ L v) hGc_mf_eq
    let w₀ : TangentSpace I' (F u) := mfderiv 𝓘(ℝ, ℝ × ℝ) I' F u (1, 0)
    let w₁ : TangentSpace I' (F u) := mfderiv 𝓘(ℝ, ℝ × ℝ) I' F u (0, 1)
    have hgram_u := hgram u hu
    have hg0 : S.g (ι (F u)) (e.symmL ℝ (ι (F u)) (νc u)) (mfderiv I' I ι (F u) w₀) = 0 := by
      have h := hgram_u.2.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [Gm, X₀] at h
      rw [hX_eq (1, 0), S.metricInCoord_apply, hφ_inv_u, hinv_u] at h
      exact h
    have hg1 : S.g (ι (F u)) (e.symmL ℝ (ι (F u)) (νc u)) (mfderiv I' I ι (F u) w₁) = 0 := by
      have h := hgram_u.2.2.2.2.2.2.2.2.2.2.2.2.2
      dsimp only [Gm, X₁] at h
      rw [hX_eq (0, 1), S.metricInCoord_apply, hφ_inv_u, hinv_u] at h
      exact h
    have hli : LinearIndependent ℝ (![w₀, w₁] : Fin 2 → TangentSpace I' (F u)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmap : c 0 • X₀ u + c 1 • X₁ u = 0 := by
        have h1 :=
          congrArg (fun ξ ↦ e.continuousLinearMapAt ℝ (ι (F u)) (mfderiv I' I ι (F u) ξ)) hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_add, map_smul, map_zero] at h1
        dsimp only [X₀, X₁]
        rw [hX_eq (1, 0), hX_eq (0, 1)]
        exact h1
      have hX0_eq : X₀ u = Real.sqrt (s₀ u) • U₀ u := by
        dsimp only [U₀]; rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs0).ne', one_smul]
      have hX1_eq : X₁ u = Real.sqrt (s₁ u) • U₁ u + Gm u (X₁ u) (U₀ u) • U₀ u := by
        dsimp only [U₁, Y₁]
        rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs1).ne', one_smul, sub_add_cancel]
      have hU00 := hgram_u.1
      have hU11 := hgram_u.2.1
      have hU01 := hgram_u.2.2.1
      have hpair1 : Gm u (c 0 • X₀ u + c 1 • X₁ u) (U₁ u) = 0 := by
        rw [hmap]; change S.metricInCoord q₀ (Gc u) 0 (U₁ u) = 0; rw [map_zero, zero_apply]
      rw [hX0_eq, hX1_eq, hGm_addL, hGm_smulL u (c 0), hGm_smulL u (Real.sqrt (s₀ u)),
        hGm_smulL u (c 1), hGm_addL, hGm_smulL u (Real.sqrt (s₁ u)),
        hGm_smulL u (Gm u (X₁ u) (U₀ u)), hU01, hU11] at hpair1
      have hc1 : c 1 = 0 := by
        have h1 : c 1 * Real.sqrt (s₁ u) = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_right (Real.sqrt_pos.mpr hs1).ne'
      have hpair0 : Gm u (c 0 • X₀ u + c 1 • X₁ u) (U₀ u) = 0 := by
        rw [hmap]; change S.metricInCoord q₀ (Gc u) 0 (U₀ u) = 0; rw [map_zero, zero_apply]
      rw [hc1, zero_smul, add_zero, hX0_eq, hGm_smulL u (c 0),
        hGm_smulL u (Real.sqrt (s₀ u)), hU00] at hpair0
      have hc0 : c 0 = 0 := by
        have h0 : c 0 * Real.sqrt (s₀ u) = 0 := by linarith
        exact (mul_eq_zero.mp h0).resolve_right (Real.sqrt_pos.mpr hs0).ne'
      intro i; fin_cases i <;> [exact hc0; exact hc1]
    have hrank : Module.finrank ℝ (TangentSpace I' (F u)) = 2 := by
      have hFu_base : F u ∈ e'.baseSet := by
        simpa [e', TangentBundle.trivializationAt_baseSet] using hFu_src
      rw [(e'.linearEquivAt ℝ (F u) hFu_base).finrank_eq, hdimN]
    let basN : Module.Basis (Fin 2) ℝ (TangentSpace I' (F u)) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hrank])
    rw [← basN.sum_repr w]
    simp only [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]
    have hb0 : basN 0 = w₀ := by simp [basN]
    have hb1 : basN 1 = w₁ := by simp [basN]
    rw [hb0, hb1, hg0, hg1, mul_zero, mul_zero, add_zero]
  -- Step 6: Shape operator `B₀`, symmetry `B₀ᵀ = B₀`, and `B₀.trace = S.expansionOnPair ...`.
  let ev : Fin 2 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), (0, 1)]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    S.metricInCoord q₀ (φ q₀)
      (fderiv ℝ νc (0, 0) (ev j) +
        S.christoffel q₀ (φ q₀) (fderiv ℝ Gc (0, 0) (ev j)) (νc (0, 0)))
      (fderiv ℝ Gc (0, 0) (ev i))
  have hB0_eq_neg : ∀ i j : Fin 2,
      B₀ i j = -S.metricInCoord q₀ (φ q₀) k₀c
        (fderiv ℝ (fderiv ℝ Gc) (0, 0) (ev j) (ev i) +
          S.christoffel q₀ (φ q₀) (fderiv ℝ Gc (0, 0) (ev j)) (fderiv ℝ Gc (0, 0) (ev i))) := by
    intro i j
    have hline : HasDerivAt (fun s : ℝ ↦ s • ev j) (ev j) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ev j)
    have h0_sm : (0 : ℝ) • ev j = (0, 0) := zero_smul ℝ (ev j)
    have hG_fd : HasFDerivAt Gc (fderiv ℝ Gc (0, 0)) ((0 : ℝ) • ev j) := by
      rw [h0_sm]; exact (hGc_at.differentiableAt (by simp)).hasFDerivAt
    have hG_d : HasDerivAt (fun s : ℝ ↦ Gc (s • ev j)) (fderiv ℝ Gc (0, 0) (ev j)) (0 : ℝ) := by
      change HasDerivAt (Gc ∘ fun s : ℝ ↦ s • ev j) (fderiv ℝ Gc (0, 0) (ev j)) (0 : ℝ)
      exact hG_fd.comp_hasDerivAt (0 : ℝ) hline
    have hν_fd : HasFDerivAt νc (fderiv ℝ νc (0, 0)) ((0 : ℝ) • ev j) := by
      rw [h0_sm]; exact (hνc_at0.differentiableAt (by simp)).hasFDerivAt
    have hν_d : HasDerivAt (fun s : ℝ ↦ νc (s • ev j)) (fderiv ℝ νc (0, 0) (ev j)) (0 : ℝ) := by
      change HasDerivAt (νc ∘ fun s : ℝ ↦ s • ev j) (fderiv ℝ νc (0, 0) (ev j)) (0 : ℝ)
      exact hν_fd.comp_hasDerivAt (0 : ℝ) hline
    have hDF_d : DifferentiableAt ℝ (fderiv ℝ Gc) (0, 0) :=
      ((hGc_at.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m :=
        1) (by norm_num)).differentiableAt
        one_ne_zero
    have hDF_fd : HasFDerivAt (fderiv ℝ Gc) (fderiv ℝ (fderiv ℝ Gc) (0, 0)) ((0 : ℝ) • ev j) := by
      rw [h0_sm]; exact hDF_d.hasFDerivAt
    have hX_d : HasDerivAt (fun s : ℝ ↦ fderiv ℝ Gc (s • ev j) (ev i))
        (fderiv ℝ (fderiv ℝ Gc) (0, 0) (ev j) (ev i)) (0 : ℝ) := by
      have h1 : HasDerivAt (fun s : ℝ ↦
        fderiv ℝ Gc (s • ev j)) (fderiv ℝ (fderiv ℝ Gc) (0, 0) (ev j)) (0 : ℝ) := by
        change HasDerivAt (fderiv ℝ Gc ∘ fun s : ℝ ↦ s • ev j) _ (0 : ℝ)
        exact hDF_fd.comp_hasDerivAt (0 : ℝ) hline
      exact (ContinuousLinearMap.apply ℝ E (ev i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have hprod := S.hasDerivWithinAt_metricInCoord (q := q₀) (s := univ)
      (mem_extChartAt_target q₀) (by rw [h0_sm, hGc0])
      hG_d.hasDerivWithinAt hν_d.hasDerivWithinAt hX_d.hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at hprod
    have h0_ev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦
          S.metricInCoord q₀ (Gc (s • ev j)) (νc (s • ev j)) (fderiv ℝ Gc (s • ev j) (ev i)) := by
      have hcont : ContinuousAt (fun s : ℝ ↦ s • ev j) (0 : ℝ) := hline.continuousAt
      have hnb : Metric.ball ((0 : ℝ), (0 : ℝ)) ρ ∈ 𝓝 ((0 : ℝ) • ev j) := by
        rw [h0_sm]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)
      filter_upwards [hcont.eventually hnb] with s hs
      have hg := hgram (s • ev j) hs
      fin_cases i
      · exact hg.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
      · exact hg.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
    have huniq := (hprod.congr_of_eventuallyEq h0_ev).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [h0_sm] at huniq
    dsimp only [B₀, Matrix.of_apply]
    rw [hνc_0] at huniq ⊢
    linarith
  have hB0_symm : B₀ᵀ = B₀ := by
    ext i j
    rw [Matrix.transpose_apply, hB0_eq_neg j i, hB0_eq_neg i j]
    have hschwarz : fderiv ℝ (fderiv ℝ Gc) (0, 0) (ev i) (ev j) =
        fderiv ℝ (fderiv ℝ Gc) (0, 0) (ev j) (ev i) :=
      ((hGc_at.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)).eq (ev i) (ev j)
    rw [hschwarz, S.christoffel_symm (fderiv ℝ Gc (0, 0) (ev i)) (fderiv ℝ Gc (0, 0) (ev j))]
  have hB0_diag : ∀ i : Fin 2,
      B₀ i i = S.g q₀ (S.connection K q₀ (mfderiv I' I ι y₀ (if i = 0 then e₁ else e₂)))
        (mfderiv I' I ι y₀ (if i = 0 then e₁ else e₂)) := by
    intro i
    have hline : HasDerivAt (fun s : ℝ ↦ s • ev i) (ev i) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ev i)
    have h0_sm : (0 : ℝ) • ev i = (0, 0) := zero_smul ℝ (ev i)
    have hG_fd : HasFDerivAt Gc (fderiv ℝ Gc (0, 0)) ((0 : ℝ) • ev i) := by
      rw [h0_sm]; exact (hGc_at.differentiableAt (by simp)).hasFDerivAt
    have hG_d : HasDerivAt (fun s : ℝ ↦ Gc (s • ev i)) (fderiv ℝ Gc (0, 0) (ev i)) (0 : ℝ) := by
      change HasDerivAt (Gc ∘ fun s : ℝ ↦ s • ev i) _ (0 : ℝ)
      exact hG_fd.comp_hasDerivAt (0 : ℝ) hline
    have hDF_d : DifferentiableAt ℝ (fderiv ℝ Gc) (0, 0) :=
      ((hGc_at.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m :=
        1) (by norm_num)).differentiableAt
        one_ne_zero
    have hDF_fd : HasFDerivAt (fderiv ℝ Gc) (fderiv ℝ (fderiv ℝ Gc) (0, 0)) ((0 : ℝ) • ev i) := by
      rw [h0_sm]; exact hDF_d.hasFDerivAt
    have hX_d : HasDerivAt (fun s : ℝ ↦ fderiv ℝ Gc (s • ev i) (ev i))
        (fderiv ℝ (fderiv ℝ Gc) (0, 0) (ev i) (ev i)) (0 : ℝ) := by
      have h1 : HasDerivAt (fun s : ℝ ↦
        fderiv ℝ Gc (s • ev i)) (fderiv ℝ (fderiv ℝ Gc) (0, 0) (ev i)) (0 : ℝ) := by
        change HasDerivAt (fderiv ℝ Gc ∘ fun s : ℝ ↦ s • ev i) _ (0 : ℝ)
        exact hDF_fd.comp_hasDerivAt (0 : ℝ) hline
      exact (ContinuousLinearMap.apply ℝ E (ev i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have hKc_diff : DifferentiableAt ℝ (coordVec (I := I) q₀ K) (φ q₀) := by
      have h1 : MDiffAt (fun x ↦ (e ⟨x, K x⟩).2) q₀ :=
        (e.mdifferentiableAt_section_iff I K hq₀_base).mp hK.2.1
      have h2 : MDiffAt ((fun x ↦ (e ⟨x, K x⟩).2) ∘ φ.symm) (φ q₀) :=
        (by rw [extChartAt_to_inv q₀]; exact h1 : MDiffAt (fun x ↦ (e ⟨x, K x⟩).2)
          (φ.symm (φ q₀))).comp (φ q₀)
          (((contMDiffOn_extChartAt_symm (I := I) (n := 1) (x := q₀)).contMDiffAt
            ((isOpen_extChartAt_target q₀).mem_nhds (mem_extChartAt_target q₀))).mdifferentiableAt
            one_ne_zero)
      have heq : coordVec (I := I) q₀ K =ᶠ[𝓝 (φ q₀)] (fun x ↦ (e ⟨x, K x⟩).2) ∘ φ.symm := by
        filter_upwards [(isOpen_extChartAt_target q₀).mem_nhds (mem_extChartAt_target q₀)] with z hz
        have hzb : φ.symm z ∈ e.baseSet := by
          simpa [e, TangentBundle.trivializationAt_baseSet, φ,
            extChartAt_source] using φ.map_target hz
        exact e.continuousLinearMapAt_apply_of_mem ℝ hzb _
      exact (mdifferentiableAt_iff_differentiableAt.mp h2).congr_of_eventuallyEq heq
    have hKc_comp : HasDerivAt (fun s : ℝ ↦ coordVec (I := I) q₀ K (Gc (s • ev i)))
        (fderiv ℝ (coordVec (I := I) q₀ K) (φ q₀) (fderiv ℝ Gc (0, 0) (ev i))) (0 : ℝ) := by
      change HasDerivAt (coordVec (I := I) q₀ K ∘ fun s : ℝ ↦ Gc (s • ev i)) _ (0 : ℝ)
      exact (by rw [h0_sm, hGc0]; exact hKc_diff.hasFDerivAt :
        HasFDerivAt (coordVec (I := I) q₀ K) (fderiv ℝ (coordVec (I := I) q₀ K) (φ q₀))
          (Gc ((0 : ℝ) • ev i))).comp_hasDerivAt (0 : ℝ) hG_d
    have hprodK := S.hasDerivWithinAt_metricInCoord (q := q₀) (s := univ)
      (mem_extChartAt_target q₀) (by rw [h0_sm, hGc0])
      hG_d.hasDerivWithinAt hKc_comp.hasDerivWithinAt hX_d.hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at hprodK
    have h0_evK : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ S.metricInCoord q₀ (Gc (s • ev i)) (coordVec (I := I) q₀ K (Gc (s • ev i)))
          (fderiv ℝ Gc (s • ev i) (ev i)) := by
      have hcont_line : ContinuousAt (fun s : ℝ ↦ s • ev i) (0 : ℝ) := hline.continuousAt
      have hcont_F : ContinuousAt (fun s : ℝ ↦ F (s • ev i)) (0 : ℝ) :=
        ContinuousAt.comp (g := F) (f :=
          fun s : ℝ ↦ s • ev i) (h0_sm.symm ▸ hF_at.continuousAt) hcont_line
      have hKn_ev : ∀ᶠ s in 𝓝 (0 : ℝ), S.IsNormalAt I' ι (F (s • ev i)) (K (ι (F (s • ev i)))) :=
        hcont_F.eventually (by
          change ∀ᶠ y' in 𝓝 (F ((0 : ℝ) • ev i)), S.IsNormalAt I' ι y' (K (ι y'))
          rw [h0_sm, hF0]; exact hK.2.2)
      have hnb_b : Metric.ball ((0 : ℝ), (0 : ℝ)) ρ ∈ 𝓝 ((0 : ℝ) • ev i) := by
        rw [h0_sm]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)
      filter_upwards [hcont_line.eventually hnb_b, hKn_ev] with s hs hKn
      obtain ⟨hLu_t, hsrc_u, _, _, _, _, _⟩ := hρ_sub hs
      have hbase_u : ι (F (s • ev i)) ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc_u
      have hinv_u (ξ : TangentSpace I (ι (F (s • ev i)))) :
          e.symmL ℝ (ι (F (s • ev i))) (e.continuousLinearMapAt ℝ (ι (F (s • ev i))) ξ) = ξ := by
        rw [Trivialization.symmL_apply e hbase_u, e.continuousLinearMapAt_apply_of_mem ℝ hbase_u]
        exact e.symm_apply_apply_mk hbase_u ξ
      have hφ_inv_u : φ.symm (Gc (s • ev i)) = ι (F (s • ev i)) :=
        φ.left_inv (by simpa [φ, extChartAt_source] using hsrc_u)
      have hφ_md : HasMFDerivAt I 𝓘(ℝ, E) φ (ι (F (s • ev i)))
          (e.continuousLinearMapAt ℝ (ι (F (s • ev i)))) := by
        refine (hasMFDerivAt_extChartAt (I := I) hsrc_u).congr_mfderiv ?_
        ext z
        rw [mfderiv_chartAt_eq_tangentCoordChange hsrc_u,
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc_u]
      have hι_md : HasMFDerivAt I' I ι (F (s • ev i)) (mfderiv I' I ι (F (s • ev i))) :=
        (hι.1 (F (s • ev i))).mdifferentiableAt (by simp) |>.hasMFDerivAt
      have hF_md : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I' F (s • ev i) (mfderiv 𝓘(ℝ, ℝ × ℝ) I' F (s • ev i)) :=
        ((hF_at_of hLu_t).mdifferentiableAt (by simp)).hasMFDerivAt
      have hGc_mf_eq : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) Gc (s • ev i) =
          (e.continuousLinearMapAt ℝ (ι (F (s • ev i)))).comp
            ((mfderiv I' I ι (F (s • ev i))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I' F (s • ev i))) :=
        (hφ_md.comp (s • ev i) (hι_md.comp (s • ev i) hF_md)).mfderiv
      have hX_eq : fderiv ℝ Gc (s • ev i) (ev i) =
          e.continuousLinearMapAt ℝ (ι (F (s • ev i)))
            (mfderiv I' I ι (F (s • ev i)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I' F (s • ev i) (ev i))) := by
        rw [mfderiv_eq_fderiv] at hGc_mf_eq
        exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] E ↦ L (ev i)) hGc_mf_eq
      symm
      rw [hX_eq, S.metricInCoord_apply, hφ_inv_u]
      dsimp only [coordVec]
      rw [hφ_inv_u, hinv_u, hinv_u]
      exact hKn _
    have huniqK := (hprodK.congr_of_eventuallyEq h0_evK).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hKc0 : coordVec (I := I) q₀ K (Gc ((0 : ℝ) • ev i)) = k₀c := by
      rw [h0_sm, hGc0]; dsimp only [coordVec, k₀c]; rw [extChartAt_to_inv q₀, hK.1]
    rw [hKc0, h0_sm] at huniqK
    rw [hB0_eq_neg i i]
    have hXe : fderiv ℝ Gc (0, 0) (ev i) =
        e.continuousLinearMapAt ℝ q₀ (mfderiv I' I ι y₀ (if i = 0 then e₁ else e₂)) := by
      fin_cases i
      · simpa [ev] using hX₀_0
      · simpa [ev] using hX₁_0
    have hconn := S.triv_connection_eq hq₀_src hK.2.1 (mfderiv I' I ι y₀ (if i = 0 then e₁ else e₂))
    rw [hK.1] at hconn
    have htriv : S.metricInCoord q₀ (φ q₀)
        (fderiv ℝ (coordVec (I := I) q₀ K) (φ q₀) (fderiv ℝ Gc (0, 0) (ev i)) +
          S.christoffel q₀ (φ q₀) (fderiv ℝ Gc (0, 0) (ev i)) k₀c)
        (fderiv ℝ Gc (0, 0) (ev i)) =
        S.g q₀ (S.connection K q₀ (mfderiv I' I ι y₀ (if i = 0 then e₁ else e₂)))
          (mfderiv I' I ι y₀ (if i = 0 then e₁ else e₂)) := by
      rw [hXe, ← hconn, S.metricInCoord_apply, extChartAt_to_inv q₀, hinv_e, hinv_e]
    linarith
  -- Step 7: Null-frame identities for `l₀`.
  have hgram0 := hgram (0, 0) (Metric.mem_ball_self hρ)
  have hl₀_frame : S.g q₀ l₀ l₀ = 0 ∧ S.g q₀ k₀ l₀ = -1 ∧
      S.g q₀ (mfderiv I' I ι y₀ e₁) l₀ = 0 ∧ S.g q₀ (mfderiv I' I ι y₀ e₂) l₀ = 0 := by
    have hN00 := hgram0.2.2.2.1
    have hN0U0 := hgram0.2.2.2.2.1
    have hN0U1 := hgram0.2.2.2.2.2.1
    have hN33 := hgram0.2.2.2.2.2.2.1
    have hN3U0 := hgram0.2.2.2.2.2.2.2.1
    have hN3U1 := hgram0.2.2.2.2.2.2.2.2.1
    have hN3N0 := hgram0.2.2.2.2.2.2.2.2.2.1
    have hN0N3 : Gm (0, 0) (N₀ (0, 0)) (N₃ (0, 0)) = 0 := by rw [hGm_symm]; exact hN3N0
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [l₀]; rw [← hGm0]
      change Gm (0, 0) ((2 * c₀)⁻¹ • (N₀ (0, 0) - N₃ (0, 0)))
        ((2 * c₀)⁻¹ • (N₀ (0, 0) - N₃ (0, 0))) = 0
      rw [hGm_smulL (0, 0) (2 * c₀)⁻¹, hGm_smulR (0, 0) (2 * c₀)⁻¹, hGm_subL, hGm_subR, hGm_subR,
        hN00, hN0N3, hN3N0, hN33]; ring
    · dsimp only [l₀]; rw [← hinv_e k₀, ← hGm0]
      change Gm (0, 0) k₀c l₀c = -1
      rw [← hνc_0]
      change Gm (0, 0) (c₀ • (N₀ (0, 0) + N₃ (0, 0)))
        ((2 * c₀)⁻¹ • (N₀ (0, 0) - N₃ (0, 0))) = -1
      rw [hGm_smulL (0, 0) c₀, hGm_smulR (0, 0) (2 * c₀)⁻¹, hGm_addL, hGm_subR, hGm_subR,
        hN00, hN0N3, hN3N0, hN33]
      field_simp [hc₀_pos.ne']
      ring
    · dsimp only [l₀]; rw [← hinv_e (mfderiv I' I ι y₀ e₁), ← hX₀_0, ← hU₀_0, ← hGm0, hGm_symm]
      change Gm (0, 0) ((2 * c₀)⁻¹ • (N₀ (0, 0) - N₃ (0, 0))) (U₀ (0, 0)) = 0
      rw [hGm_smulL (0, 0) (2 * c₀)⁻¹, hGm_subL, hN0U0, hN3U0]; ring
    · dsimp only [l₀]; rw [← hinv_e (mfderiv I' I ι y₀ e₂), ← hX₁_0, ← hU₁_0, ← hGm0, hGm_symm]
      change Gm (0, 0) ((2 * c₀)⁻¹ • (N₀ (0, 0) - N₃ (0, 0))) (U₁ (0, 0)) = 0
      rw [hGm_smulL (0, 0) (2 * c₀)⁻¹, hGm_subL, hN0U1, hN3U1]; ring
  -- Assemble the final existential witness.
  refine ⟨ρ, ν, l₀, B₀, hρ,
    fun u hu ↦ (hF_at_of (hρ_sub hu).1).contMDiffWithinAt,
    fun u hu ↦ ?_,
    fun u hu ↦ (hρ_sub hu).2.1,
    ?_, fun _ _ ↦ rfl, ?_, fun u hu _ ↦ hnorm_all u hu, hl₀_frame, hB0_symm, ?_, fun i j ↦ ?_⟩
  · obtain ⟨hLu_t, hsrc_u, hs0, hs1, hsT, hsW, _⟩ := hρ_sub hu
    have hbase_u : ι (F u) ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc_u
    exact (contMDiffAt_trivSymmL (hιF_at_of hLu_t)
      (hνc_at_of hLu_t hsrc_u hs0 hs1 hsT hsW).contMDiffAt hbase_u).contMDiffWithinAt
  · refine TotalSpace.ext (by dsimp [ν]; rw [hF0]) (heq_of_eq ?_)
    dsimp only [ν]; rw [hF0, hνc_0]; exact hinv_e k₀
  · intro u hu
    have hsrc_u := (hρ_sub hu).2.1
    have hbase_u : ι (F u) ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc_u
    have hφ_inv_u : φ.symm (Gc u) = ι (F u) :=
      φ.left_inv (by simpa [φ, extChartAt_source] using hsrc_u)
    have hinv_T : e.symmL ℝ (ι (F u)) (Tc u) = S.timeOrientation (ι (F u)) := by
      dsimp only [Tc]
      rw [Trivialization.symmL_apply e hbase_u, e.continuousLinearMapAt_apply_of_mem ℝ hbase_u]
      exact e.symm_apply_apply_mk hbase_u _
    have hg_u := hgram u hu
    have hTneg : S.g (ι (F u)) (e.symmL ℝ (ι (F u)) (νc u)) (S.timeOrientation (ι (F u))) < 0 := by
      rw [← hinv_T, ← hφ_inv_u]
      exact hg_u.2.2.2.2.2.2.2.2.2.2.2.1
    have hgg0 : S.g (ι (F u)) (e.symmL ℝ (ι (F u)) (νc u)) (e.symmL ℝ (ι (F u)) (νc u)) = 0 := by
      rw [← hφ_inv_u]
      exact hg_u.2.2.2.2.2.2.2.2.2.2.1
    have hne0 : e.symmL ℝ (ι (F u)) (νc u) ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_apply] at hTneg; exact lt_irrefl 0 hTneg
    exact ⟨⟨hne0, hgg0⟩, hTneg⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    rw [hB0_diag 0, hB0_diag 1]
    simp only [expansionOnPair, Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rfl
  · dsimp only
    have hEq_νc : (fun u ↦
      e.continuousLinearMapAt ℝ (ν u).proj (ν u).snd) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] νc := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)] with u hu
      have hbase_u : ι (F u) ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet] using (hρ_sub hu).2.1
      change e.continuousLinearMapAt ℝ (ι (F u)) (e.symmL ℝ (ι (F u)) (νc u)) = νc u
      rw [Trivialization.symmL_apply e hbase_u, e.continuousLinearMapAt_apply_of_mem ℝ hbase_u]
      exact congrArg Prod.snd (e.apply_mk_symm hbase_u (νc u))
    rw [hEq_νc.fderiv_eq, hEq_νc.eq_of_nhds]
    rfl

end Spacetime

end Lorentzian
