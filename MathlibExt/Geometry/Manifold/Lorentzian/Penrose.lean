/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.NullFocusing
public import MathlibExt.Geometry.Manifold.Lorentzian.GlobalHyperbolicity

/-!
# Penrose's Singularity Theorem

This file proves the four-dimensional Penrose black hole singularity theorem: a connected,
Hausdorff, second-countable smooth four-dimensional spacetime `(M, g, ∇, T)` satisfying the null
convergence condition (`Ric(k, k) ≥ 0` for all null vectors `k`), possessing a noncompact Cauchy
hypersurface `C`, and containing a closed trapped surface `ι : N → M` is future null geodesically
incomplete.

## Proof outline

Suppose for contradiction that `S` is future null geodesically complete, so every future-directed
null geodesic `S.maxGeo p` is defined on `[0, ∞)`.

1. **Compactness of the normalized future null normal bundle.** Let `N₁ ⊆ TM` be the set of
   future-directed null vectors `k ∈ T_{ι y} M` normal to `ι` at `y ∈ N` and normalized by
   `g(k, T(ι y)) = -1`. Covering the compact surface `N` by finitely many compact chart
   neighborhoods and bounding the Euclidean fiber norm via the Wick-rotated Riemannian metric
   (`wickInner_le_of_isFutureCausal`), `N₁` is a finite union of compact images and hence compact
   (`isCompact_normalizedNullNormal`).
2. **Uniform focusing cutoff.** For every `p ∈ N₁`, the trapped-surface condition supplies
   negative null expansion `θ₀ < 0`. By the quantitative null focusing theorem
   (`mem_chronologicalFuture_of_neg_expansion`), `(S.maxGeo p b_p).proj ∈ I⁺(range ι)` at
   `b_p := 2 / (-θ₀) + 1`. By openness of `I⁺(range ι)` and continuity of `maxGeo`, this persists
   on an open neighborhood `U_p` of `p` in `TM`. Covering compact `N₁` by finitely many `U_p` and
   applying `pushUp_along_futureNullGeodesic` yields a uniform cutoff `B > 0` such that
   `(S.maxGeo p t).proj ∈ I⁺(range ι)` for all `p ∈ N₁` and all `t ≥ B`.
3. **Compactness of the future horismos.** Every point `r ∈ frontier (I⁺(range ι))` either lies
   on `range ι` (reached at `t = 0` by a normalized future null normal) or lies outside `range ι`
   and is reached by an achronal future null geodesic from `range ι`
   (`exists_achronal_null_geodesic_of_mem_frontier`), which is normal to `ι`
   (`isNormalAt_of_achronal_null_geodesic`) and must arrive at normalized parameter `t < B` since
   `r ∉ I⁺(range ι)`. Thus `frontier (I⁺(range ι))` is a closed subset of the compact image of
   `[0, B] × N₁` under the geodesic exponential map, hence compact.
4. **Topological contradiction.** This contradicts `not_isCompact_frontier_chronologicalFuture`,
   which states that the frontier of `I⁺(range ι)` is noncompact whenever `M` admits a noncompact
   Cauchy hypersurface `C`.

## Main results

* `Lorentzian.Spacetime.normalizedNullNormal`: the normalized future null normal bundle of a
  submanifold `ι : N → M`.
* `Lorentzian.Spacetime.isCompact_normalizedNullNormal`: compactness of `normalizedNullNormal`
  for a compact spacelike immersion.
* `Lorentzian.Spacetime.penrose_singularity_theorem`: Penrose's 1965 singularity theorem in four
  dimensions.

## References

* R. Penrose, *Gravitational collapse and space-time singularities*, Phys. Rev. Lett. 14 (1965),
  57–59.
* J. Senovilla and D. Garfinkle, *The 1965 Penrose singularity theorem*, Class. Quantum Grav. 32
  (2015), §4, Theorem 2 (arXiv:1410.5226).
* E. Witten, *Light rays, singularities, and all that*, Rev. Mod. Phys. 92 (2020), §5.6
  (arXiv:1901.03928).
-/

@[expose] public section

open Bundle Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lorentzian

namespace Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Continuity of `x ↦ S.metricInCoord q (α x) (u x) (v x)` via finite-basis expansion. -/
private lemma continuousOn_metricInCoord_apply [T2Space M] [I.Boundaryless] {S : Spacetime I M}
    {X : Type*} [TopologicalSpace X] {q : M} {s : Set X}
    {α u v : X → E} (hα : ContinuousOn α s) (hα_tgt : ∀ x ∈ s, α x ∈ (extChartAt I q).target)
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ S.metricInCoord q (α x) (u x) (v x)) s := by
  let bas := Module.finBasis ℝ E
  have hEq : (fun x ↦ S.metricInCoord q (α x) (u x) (v x)) =
      fun x ↦ ∑ a, ∑ b, (bas.repr (u x) a * bas.repr (v x) b) *
        S.metricInCoord q (α x) (bas a) (bas b) := funext fun x ↦ by
    conv_lhs => rw [← bas.sum_repr (u x), ← bas.sum_repr (v x)]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hEq]
  refine continuousOn_finsetSum Finset.univ fun a _ ↦ continuousOn_finsetSum Finset.univ fun b _ ↦
    ?_
  have h1 := (LinearMap.toContinuousLinearMap (bas.coord a)).continuous.comp_continuousOn hu
  have h2 := (LinearMap.toContinuousLinearMap (bas.coord b)).continuous.comp_continuousOn hv
  have h3 : ContinuousOn (fun x ↦ S.metricInCoord q (α x) (bas a) (bas b)) s :=
    ((((S.contDiffOn_metricInCoord q).clm_apply (contDiffOn_const (c := bas a))).clm_apply
      (contDiffOn_const (c := bas b))).continuousOn).comp hα hα_tgt
  exact (h1.mul h2).mul h3

/-- The normalized future null normal bundle of `ι : N → M`: pairs `p = ⟨ι y, k⟩ ∈ TM` with `k`
future-directed null, normal to `ι` at `y`, and normalized by `g(k, T(ι y)) = -1`. -/
def normalizedNullNormal (S : Spacetime I M)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (ι : N → M) : Set (TangentBundle I M) :=
  {p : TangentBundle I M |
    ∃ y : N, p.proj = ι y ∧ S.IsFutureNull p.proj p.snd ∧
      (∀ h : p.proj = ι y, S.IsNormalAt I' ι y (h ▸ p.snd)) ∧
      S.g p.proj p.snd (S.timeOrientation p.proj) = -1}

/-- **Compactness of the normalized future null normal bundle.**
For any smooth injective map `ι : N → M` from a compact Hausdorff boundaryless finite-dimensional
smooth manifold `N` into a nontrivial finite-dimensional spacetime `S`, the normalized future null
normal bundle `S.normalizedNullNormal I' ι` is compact in `TangentBundle I M`. -/
theorem isCompact_normalizedNullNormal [T2Space M] [I.Boundaryless]
    (S : Spacetime I M)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [T2Space N] [CompactSpace N] (hdimM : 0 < Module.finrank ℝ E)
    {ι : N → M} (hι : ContMDiff I' I ∞ ι) (hι_inj : Function.Injective ι) :
    IsCompact (S.normalizedNullNormal I' ι) := by
  have : LocallyCompactSpace H' := I'.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H' N
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdimM
  -- For each `y₀ : N`, build a compact neighborhood `K y₀ ∈ 𝓝 y₀` and a compact `C y₀ ⊆ N₁`
  -- covering every `p ∈ N₁` whose basepoint lies in `ι '' K y₀`.
  have hloc : ∀ y₀ : N, ∃ (K : Set N) (C : Set (TangentBundle I M)),
      K ∈ 𝓝 y₀ ∧ IsCompact C ∧ C ⊆ S.normalizedNullNormal I' ι ∧
      ∀ p ∈ S.normalizedNullNormal I' ι, (∃ y ∈ K, p.proj = ι y) → p ∈ C := by
    intro y₀
    let q₀ : M := ι y₀
    let φ₀ := extChartAt I q₀
    let e₀ := trivializationAt E (TangentSpace I) q₀
    let φ' := extChartAt I' y₀
    let e' := trivializationAt E' (TangentSpace I') y₀
    let U₀ : Set N := (chartAt H' y₀).source ∩ ι ⁻¹' (chartAt H q₀).source
    have hU₀_open : IsOpen U₀ :=
      (chartAt H' y₀).open_source.inter ((chartAt H q₀).open_source.preimage hι.continuous)
    have hy₀_U₀ : y₀ ∈ U₀ := ⟨mem_chart_source H' y₀, mem_chart_source H q₀⟩
    obtain ⟨K, hK_comp, hy_int, hK_sub⟩ := exists_compact_subset hU₀_open hy₀_U₀
    have hK_nhds : K ∈ 𝓝 y₀ := mem_interior_iff_mem_nhds.mp hy_int
    have hK_src' : ∀ y ∈ K, y ∈ (chartAt H' y₀).source := fun y hy ↦ (hK_sub hy).1
    have hK_src : ∀ y ∈ K, ι y ∈ (chartAt H q₀).source := fun y hy ↦ (hK_sub hy).2
    have hK_base : ∀ y ∈ K, ι y ∈ e₀.baseSet := fun y hy ↦ by
      simpa [e₀, TangentBundle.trivializationAt_baseSet] using hK_src y hy
    have hK_base' : ∀ y ∈ K, y ∈ e'.baseSet := fun y hy ↦ by
      simpa [e', TangentBundle.trivializationAt_baseSet] using hK_src' y hy
    have hK_tgt : ∀ y ∈ K, φ₀ (ι y) ∈ φ₀.target := fun y hy ↦
      φ₀.map_source (by simpa [φ₀, extChartAt_source] using hK_src y hy)
    have hK_tgt' : ∀ y ∈ K, φ' y ∈ φ'.target := fun y hy ↦
      φ'.map_source (by simpa [φ', extChartAt_source] using hK_src' y hy)
    have hinv₀ : ∀ y ∈ K, φ₀.symm (φ₀ (ι y)) = ι y := fun y hy ↦
      φ₀.left_inv (by simpa [φ₀, extChartAt_source] using hK_src y hy)
    have hinv_e₀ : ∀ y ∈ K, ∀ v : E, e₀.continuousLinearMapAt ℝ (ι y) (e₀.symmL ℝ (ι y) v) = v :=
      fun y hy v ↦ by
        rw [e₀.continuousLinearMapAt_apply_of_mem ℝ (hK_base y hy),
          Trivialization.symmL_apply e₀ (hK_base y hy)]
        exact congrArg Prod.snd (e₀.apply_mk_symm (hK_base y hy) v)
    have hinv_e₀' : ∀ y ∈ K, ∀ w : TangentSpace I (ι y),
        e₀.symmL ℝ (ι y) (e₀.continuousLinearMapAt ℝ (ι y) w) = w := fun y hy w ↦ by
      rw [Trivialization.symmL_apply e₀ (hK_base y hy),
        e₀.continuousLinearMapAt_apply_of_mem ℝ (hK_base y hy)]
      exact e₀.symm_apply_apply_mk (hK_base y hy) w
    have hφ₀ι_cont : ContinuousOn (fun y ↦ φ₀ (ι y)) K :=
      (continuousOn_extChartAt q₀).comp hι.continuous.continuousOn
        (fun y hy ↦ by simpa [extChartAt_source] using hK_src y hy)
    have hφ'_cont : ContinuousOn φ' K :=
      (continuousOn_extChartAt (I :=
        I') y₀).mono (fun y hy ↦ by simpa [extChartAt_source] using hK_src' y hy)
    -- Coordinate representation of the time orientation along `ι` on `K`.
    let T_c : N → E := fun y ↦ e₀.continuousLinearMapAt ℝ (ι y) (S.timeOrientation (ι y))
    have hTc_cont : ContinuousOn T_c K := by
      intro y hy
      have hbase := hK_base y hy
      have hT_sm : ContMDiffAt I I.tangent ∞ (T% S.timeOrientation) (ι y) :=
        S.timeOrientation_contMDiff (ι y)
      have h1 : ContinuousAt (fun z ↦
        (e₀ (⟨ι z, S.timeOrientation (ι z)⟩ : TangentBundle I M)).2) y := by
        have hcomp := (hT_sm.comp y (hι y)).continuousAt
        have h2 := (e₀.continuousOn.continuousAt
          ((e₀.open_source).mem_nhds (by simpa [Trivialization.mem_source] using hbase))).comp hcomp
        exact continuous_snd.continuousAt.comp h2
      refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (hU₀_open.mem_nhds (hK_sub hy))] with z hz
        have hbz : ι z ∈ e₀.baseSet := by
          simpa [e₀, TangentBundle.trivializationAt_baseSet] using hz.2
        exact e₀.continuousLinearMapAt_apply_of_mem ℝ hbz _
      · exact e₀.continuousLinearMapAt_apply_of_mem ℝ hbase _
    -- Step A1: Positive lower bound `c₀` on `-g(T(ι y), T(ι y))` over compact `K`.
    have hTT_eq : ∀ y ∈ K,
        -S.g (ι y) (S.timeOrientation (ι y)) (S.timeOrientation (ι y)) =
          -S.metricInCoord q₀ (φ₀ (ι y)) (T_c y) (T_c y) := fun y hy ↦ by
      rw [S.metricInCoord_apply, hinv₀ y hy, hinv_e₀' y hy]
    have hTT_cont : ContinuousOn (fun y ↦
      -S.g (ι y) (S.timeOrientation (ι y)) (S.timeOrientation (ι y))) K :=
      (continuousOn_metricInCoord_apply hφ₀ι_cont hK_tgt hTc_cont hTc_cont).neg.congr
        fun y hy ↦ hTT_eq y hy
    obtain ⟨y_c, hy_c, hy_c_min⟩ := hK_comp.exists_isMinOn ⟨y₀, mem_of_mem_nhds hK_nhds⟩ hTT_cont
    let c₀ : ℝ := -S.g (ι y_c) (S.timeOrientation (ι y_c)) (S.timeOrientation (ι y_c))
    have hc₀_pos : 0 < c₀ := neg_pos.mpr (S.timeOrientation_timelike (ι y_c))
    have hc₀_le : ∀ y ∈ K, c₀ ≤ -S.g (ι y) (S.timeOrientation (ι y)) (S.timeOrientation (ι y)) :=
      fun y hy ↦ hy_c_min hy
    -- Step A2: Positive lower bound `m₀` on `wickInner (ι y) (e₀.symmL v) (e₀.symmL v)` over `K ×
    -- sphere 0 1`.
    let W_c : N × E → ℝ := fun z ↦
      S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 z.2 -
        (2 / S.metricInCoord q₀ (φ₀ (ι z.1)) (T_c z.1) (T_c z.1)) *
          (S.metricInCoord q₀ (φ₀ (ι z.1)) (T_c z.1) z.2) ^ 2
    have hW_eq : ∀ y ∈ K, ∀ v : E,
        S.wickInner (ι y) (e₀.symmL ℝ (ι y) v) (e₀.symmL ℝ (ι y) v) = W_c (y, v) := fun y hy v ↦ by
      rw [S.wickInner_apply]
      dsimp only [W_c]
      rw [S.metricInCoord_apply, S.metricInCoord_apply, S.metricInCoord_apply,
        hinv₀ y hy, hinv_e₀' y hy, sq]
    have hW_cont : ContinuousOn W_c (K ×ˢ Metric.sphere (0 : E) 1) := by
      have hα : ContinuousOn (fun z : N × E ↦ φ₀ (ι z.1)) (K ×ˢ Metric.sphere (0 : E) 1) :=
        hφ₀ι_cont.comp continuousOn_fst (fun z hz ↦ hz.1)
      have hα_t : ∀ z ∈ K ×ˢ Metric.sphere (0 : E) 1, φ₀ (ι z.1) ∈ φ₀.target :=
        fun z hz ↦ hK_tgt z.1 hz.1
      have hT' : ContinuousOn (fun z : N × E ↦ T_c z.1) (K ×ˢ Metric.sphere (0 : E) 1) :=
        hTc_cont.comp continuousOn_fst (fun z hz ↦ hz.1)
      have hv' : ContinuousOn (fun z : N × E ↦ z.2) (K ×ˢ Metric.sphere (0 : E) 1) :=
        continuousOn_snd
      have h1 := continuousOn_metricInCoord_apply (S := S) hα hα_t hv' hv'
      have h2 := continuousOn_metricInCoord_apply (S := S) hα hα_t hT' hT'
      have h3 := continuousOn_metricInCoord_apply (S := S) hα hα_t hT' hv'
      have h2ne : ∀ z ∈ K ×ˢ Metric.sphere (0 : E) 1,
        S.metricInCoord q₀ (φ₀ (ι z.1)) (T_c z.1) (T_c z.1) ≠ 0 :=
        fun z hz ↦ by
          rw [S.metricInCoord_apply]
          change S.g (φ₀.symm (φ₀ (ι z.1))) (e₀.symmL ℝ (φ₀.symm (φ₀ (ι z.1))) (T_c z.1))
            (e₀.symmL ℝ (φ₀.symm (φ₀ (ι z.1))) (T_c z.1)) ≠ 0
          rw [hinv₀ z.1 hz.1, hinv_e₀' z.1 hz.1]
          exact (S.timeOrientation_timelike (ι z.1)).ne
      exact h1.sub ((continuousOn_const.div h2 h2ne).mul (h3.pow 2))
    have hKS_comp : IsCompact (K ×ˢ Metric.sphere (0 : E) 1) :=
      hK_comp.prod (isCompact_sphere (0 : E) 1)
    have hKS_ne : (K ×ˢ Metric.sphere (0 : E) 1).Nonempty := by
      obtain ⟨u₀, hu₀⟩ := NormedSpace.sphere_nonempty (E := E) (x := (0 : E)) |>.mpr zero_le_one
      exact ⟨(y₀, u₀), mem_of_mem_nhds hK_nhds, hu₀⟩
    obtain ⟨z_m, hz_m, hz_m_min⟩ := hKS_comp.exists_isMinOn hKS_ne hW_cont
    let m₀ : ℝ := W_c z_m
    have hm₀_pos : 0 < m₀ := by
      dsimp only [m₀]
      rw [← hW_eq z_m.1 hz_m.1 z_m.2]
      refine S.wickInner_pos (ι z_m.1) _ ?_
      intro h0
      have hv0 : z_m.2 = 0 := by
        have h1 := congrArg (e₀.continuousLinearMapAt ℝ (ι z_m.1)) h0
        rw [hinv_e₀ z_m.1 hz_m.1 z_m.2, map_zero] at h1
        exact h1
      have hnorm1 : ‖z_m.2‖ = 1 := by simpa [Metric.mem_sphere] using hz_m.2
      rw [hv0, norm_zero] at hnorm1
      norm_num at hnorm1
    let R₀ : ℝ := Real.sqrt (2 / (c₀ * m₀)) + 1
    -- Step B: Define the closed coordinate slice `F₀ ⊆ K × closedBall 0 R₀`.
    let bas' := Module.finBasis ℝ E'
    let G_ι : E' → E := fun z ↦ φ₀ (ι (φ'.symm z))
    let V' : Set E' := φ'.target ∩ φ'.symm ⁻¹' U₀
    have hV'_open : IsOpen V' :=
      (continuousOn_extChartAt_symm (I := I') y₀).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := I') y₀) hU₀_open
    have hG_sm : ContDiffOn ℝ ∞ G_ι V' := by
      have h1 : ContMDiffOn 𝓘(ℝ, E') I' ∞ φ'.symm V' :=
        (contMDiffOn_extChartAt_symm (I := I') (x := y₀)).mono inter_subset_left
      have h2 : ContMDiffOn 𝓘(ℝ, E') I ∞ (fun z ↦ ι (φ'.symm z)) V' :=
        hι.comp_contMDiffOn h1
      have h3 : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ G_ι V' :=
        (contMDiffOn_extChartAt (I := I) (x := q₀)).comp h2
          (fun z hz ↦ by simpa [extChartAt_source] using hz.2.2)
      exact contMDiffOn_iff_contDiffOn.mp h3
    have hφ'_V' : ∀ y ∈ K, φ' y ∈ V' := fun y hy ↦
      ⟨hK_tgt' y hy, by
        change φ'.symm (φ' y) ∈ U₀
        rw [φ'.left_inv (by simpa [φ', extChartAt_source] using hK_src' y hy)]
        exact hK_sub hy⟩
    have hDG_eq : ∀ y ∈ K, ∀ a,
        fderiv ℝ G_ι (φ' y) (bas' a) =
          e₀.continuousLinearMapAt ℝ (ι y) (mfderiv I' I ι y (e'.symmL ℝ y (bas' a))) := by
      intro y hy a
      have hsrc' := hK_src' y hy
      have hsrc := hK_src y hy
      have hbase' := hK_base' y hy
      have hφ_y : φ'.symm (φ' y) = y := φ'.left_inv (by simpa [φ', extChartAt_source] using hsrc')
      have hsym_md : HasMFDerivAt 𝓘(ℝ, E') I' φ'.symm (φ' y) (hφ_y.symm ▸ e'.symmL ℝ y) := by
        have h1 := (((contMDiffOn_extChartAt_symm (I := I') (n := ∞) (x := y₀)).contMDiffAt
          ((isOpen_extChartAt_target (I := I') y₀).mem_nhds (hK_tgt' y hy))).mdifferentiableAt
          (by simp)).hasMFDerivAt
        have hφ'_md : HasMFDerivAt I' 𝓘(ℝ, E') φ' y (e'.continuousLinearMapAt ℝ y) := by
          refine (hasMFDerivAt_extChartAt (I := I') hsrc').congr_mfderiv ?_
          ext z
          rw [mfderiv_chartAt_eq_tangentCoordChange hsrc',
            TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc']
        have hφ'_pt : HasMFDerivAt I' 𝓘(ℝ, E') φ' (φ'.symm (φ' y))
            (e'.continuousLinearMapAt ℝ (φ'.symm (φ' y))) := by
          rw [hφ_y]; exact hφ'_md
        have hcomp := hφ'_pt.comp (φ' y) h1
        have hid : id =ᶠ[𝓝 (φ' y)] (φ' ∘ φ'.symm) :=
          Filter.eventually_of_mem ((isOpen_extChartAt_target (I := I') y₀).mem_nhds (hK_tgt' y hy))
            fun z hz ↦ (φ'.right_inv hz).symm
        have hEq' : (e'.continuousLinearMapAt ℝ (φ'.symm (φ' y))).comp
            (mfderiv 𝓘(ℝ, E') I' φ'.symm (φ' y)) = ContinuousLinearMap.id ℝ E' :=
          (hcomp.congr_of_eventuallyEq hid).mfderiv.symm.trans
            (hasMFDerivAt_id (I := 𝓘(ℝ, E')) (φ' y)).mfderiv
        have hinv' : ∀ w : TangentSpace I' y, e'.symmL ℝ y (e'.continuousLinearMapAt ℝ y w) = w :=
          fun w ↦ by
          rw [Trivialization.symmL_apply e' hbase', e'.continuousLinearMapAt_apply_of_mem ℝ hbase']
          exact e'.symm_apply_apply_mk hbase' w
        refine h1.congr_mfderiv ?_
        have haux : ∀ {a₁ a₂ : N} (h : a₁ = a₂) (L : E' →L[ℝ] TangentSpace I' a₁)
            (hL : (e'.continuousLinearMapAt ℝ a₁).comp L = ContinuousLinearMap.id ℝ E')
            (hinv : ∀ w : TangentSpace I' a₂, e'.symmL ℝ a₂ (e'.continuousLinearMapAt ℝ a₂ w) = w),
            L = h.symm ▸ e'.symmL ℝ a₂ := by
          rintro a₁ _ rfl L hL hinv
          ext z
          have hz := congrArg (fun T : E' →L[ℝ] E' ↦ T z) hL
          have h2 := congrArg (e'.symmL ℝ a₁) hz
          change e'.symmL ℝ a₁ (e'.continuousLinearMapAt ℝ a₁ (L z)) = e'.symmL ℝ a₁ z at h2
          exact (hinv (L z)).symm.trans h2
        exact haux hφ_y _ hEq' hinv'
      have hφ₀_md : HasMFDerivAt I 𝓘(ℝ, E) φ₀ (ι (φ'.symm (φ' y)))
          (e₀.continuousLinearMapAt ℝ (ι (φ'.symm (φ' y)))) := by
        rw [hφ_y]
        refine (hasMFDerivAt_extChartAt (I := I) hsrc).congr_mfderiv ?_
        ext z
        rw [mfderiv_chartAt_eq_tangentCoordChange hsrc,
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc]
      have hι_md : HasMFDerivAt I' I ι (φ'.symm (φ' y)) (mfderiv I' I ι (φ'.symm (φ' y))) :=
        (hι _).mdifferentiableAt (by simp) |>.hasMFDerivAt
      have hcomp := hφ₀_md.comp (φ' y) (hι_md.comp (φ' y) hsym_md)
      have hfd0 : HasFDerivAt G_ι
          ((e₀.continuousLinearMapAt ℝ (ι (φ'.symm (φ' y)))).comp
            ((mfderiv I' I ι (φ'.symm (φ' y))).comp (hφ_y.symm ▸ e'.symmL ℝ y))) (φ' y) :=
        hasMFDerivAt_iff_hasFDerivAt.mp hcomp
      rw [hfd0.fderiv]
      have haux : ∀ {a₁ a₂ : N} (h : a₁ = a₂) (L : E' →L[ℝ] TangentSpace I' a₂),
          e₀.continuousLinearMapAt ℝ (ι a₁) (mfderiv I' I ι a₁ ((h.symm ▸ L) (bas' a))) =
            e₀.continuousLinearMapAt ℝ (ι a₂) (mfderiv I' I ι a₂ (L (bas' a))) := by
        rintro _ _ rfl _; rfl
      exact haux hφ_y (e'.symmL ℝ y)
    let F₀ : Set (N × E) :=
      {z ∈ K ×ˢ Metric.closedBall (0 : E) R₀ |
        S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 z.2 = 0 ∧
        S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 (T_c z.1) = -1 ∧
        ∀ a, S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 (fderiv ℝ G_ι (φ' z.1) (bas' a)) = 0}
    have hKB_comp : IsCompact (K ×ˢ Metric.closedBall (0 : E) R₀) :=
      hK_comp.prod (isCompact_closedBall (0 : E) R₀)
    have hF₀_comp : IsCompact F₀ := by
      have hα : ContinuousOn (fun z : N × E ↦ φ₀ (ι z.1)) (K ×ˢ Metric.closedBall (0 : E) R₀) :=
        hφ₀ι_cont.comp continuousOn_fst (fun z hz ↦ hz.1)
      have hα_t : ∀ z ∈ K ×ˢ Metric.closedBall (0 : E) R₀, φ₀ (ι z.1) ∈ φ₀.target :=
        fun z hz ↦ hK_tgt z.1 hz.1
      have hT' : ContinuousOn (fun z : N × E ↦ T_c z.1) (K ×ˢ Metric.closedBall (0 : E) R₀) :=
        hTc_cont.comp continuousOn_fst (fun z hz ↦ hz.1)
      have hv' : ContinuousOn (fun z : N × E ↦ z.2) (K ×ˢ Metric.closedBall (0 : E) R₀) :=
        continuousOn_snd
      have h1_c := continuousOn_metricInCoord_apply (S := S) hα hα_t hv' hv'
      have h2_c := continuousOn_metricInCoord_apply (S := S) hα hα_t hv' hT'
      have h3_c : ∀ a, ContinuousOn
          (fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 (fderiv ℝ G_ι (φ' z.1) (bas' a)))
          (K ×ˢ Metric.closedBall (0 : E) R₀) := fun a ↦ by
        have hDG_c : ContinuousOn (fun z : N × E ↦ fderiv ℝ G_ι (φ' z.1) (bas' a))
            (K ×ˢ Metric.closedBall (0 : E) R₀) := by
          have hfd_c : ContinuousOn (fderiv ℝ G_ι) V' :=
            (hG_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤
              ∞)).continuousOn_fderiv_of_isOpen hV'_open le_rfl
          exact ((ContinuousLinearMap.apply ℝ E (bas' a)).continuous.comp_continuousOn hfd_c).comp
            (hφ'_cont.comp continuousOn_fst fun z hz ↦ hz.1) (fun z hz ↦ hφ'_V' z.1 hz.1)
        exact continuousOn_metricInCoord_apply (S := S) hα hα_t hv' hDG_c
      have hEq : F₀ = (K ×ˢ Metric.closedBall (0 : E) R₀) ∩
          ((fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 z.2) ⁻¹' {0} ∩
          ((fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 (T_c z.1)) ⁻¹' {-1} ∩
          ⋂ a, (fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2
            (fderiv ℝ G_ι (φ' z.1) (bas' a))) ⁻¹' {0})) := by
        ext z
        simp only [F₀, mem_inter_iff, mem_iInter, mem_preimage, mem_singleton_iff]
        rfl
      rw [hEq]
      have hcl : IsClosed ((K ×ˢ Metric.closedBall (0 : E) R₀) ∩
          ((fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 z.2) ⁻¹' {0} ∩
          ((fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 (T_c z.1)) ⁻¹' {-1} ∩
          ⋂ a, (fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2
            (fderiv ℝ G_ι (φ' z.1) (bas' a))) ⁻¹' {0}))) := by
        have hS1 :=
          h1_c.preimage_isClosed_of_isClosed hKB_comp.isClosed (isClosed_singleton (x := (0 : ℝ)))
        have hS2 :=
          h2_c.preimage_isClosed_of_isClosed hKB_comp.isClosed (isClosed_singleton (x := (-1 : ℝ)))
        have hS3 : IsClosed (⋂ a, (K ×ˢ Metric.closedBall (0 : E) R₀) ∩
            (fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2
              (fderiv ℝ G_ι (φ' z.1) (bas' a))) ⁻¹' {(0 : ℝ)}) :=
          isClosed_iInter fun a ↦ (h3_c a).preimage_isClosed_of_isClosed hKB_comp.isClosed
            (isClosed_singleton (x := (0 : ℝ)))
        have hEq2 : (K ×ˢ Metric.closedBall (0 : E) R₀) ∩
            ((fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 z.2) ⁻¹' {0} ∩
            ((fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 (T_c z.1)) ⁻¹' {-1} ∩
            ⋂ a, (fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2
              (fderiv ℝ G_ι (φ' z.1) (bas' a))) ⁻¹' {0})) =
            ((K ×ˢ Metric.closedBall (0 : E) R₀) ∩
              (fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 z.2) ⁻¹' {0}) ∩
            (((K ×ˢ Metric.closedBall (0 : E) R₀) ∩
              (fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2 (T_c z.1)) ⁻¹' {-1}) ∩
            (⋂ a, (K ×ˢ Metric.closedBall (0 : E) R₀) ∩
              (fun z : N × E ↦ S.metricInCoord q₀ (φ₀ (ι z.1)) z.2
                (fderiv ℝ G_ι (φ' z.1) (bas' a))) ⁻¹' {0})) := by
          ext z
          simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_singleton_iff]
          exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨h0, h1⟩, ⟨h0, h2⟩, fun i ↦ ⟨h0, h3 i⟩⟩,
            fun ⟨⟨h0, h1⟩, ⟨_, h2⟩, h3⟩ ↦ ⟨h0, h1, h2, fun i ↦ (h3 i).2⟩⟩
        rw [hEq2]
        exact hS1.inter (hS2.inter hS3)
      exact hKB_comp.of_isClosed_subset hcl inter_subset_left
    -- Map `F₀` into `TangentBundle I M` via `ψ (y, v) = ⟨ι y, e₀.symmL ℝ (ι y) v⟩`.
    let ψ : N × E → TangentBundle I M := fun z ↦ ⟨ι z.1, e₀.symmL ℝ (ι z.1) z.2⟩
    have hψ_cont : ContinuousOn ψ F₀ := by
      intro z hz
      have hsm : ContMDiffAt (I'.prod 𝓘(ℝ, E)) I.tangent ∞ ψ z :=
        contMDiffAt_trivSymmL (I := I) (q := q₀)
          ((hι z.1).comp z (contMDiff_fst.contMDiffAt))
          (contMDiff_snd.contMDiffAt)
          (hK_src z.1 hz.1.1)
      exact hsm.continuousAt.continuousWithinAt
    refine ⟨K, ψ '' F₀, hK_nhds, hF₀_comp.image_of_continuousOn hψ_cont, ?_, ?_⟩
    · rintro _ ⟨⟨y, v⟩, ⟨⟨hyK, _⟩, hnull_c, hT_c, hnorm_c⟩, rfl⟩
      have hmc (u₁ u₂ : E) : S.metricInCoord q₀ (φ₀ (ι y)) u₁ u₂ =
          S.g (ι y) (e₀.symmL ℝ (ι y) u₁) (e₀.symmL ℝ (ι y) u₂) := by
        rw [S.metricInCoord_apply]
        change S.g (φ₀.symm (φ₀ (ι y))) (e₀.symmL ℝ (φ₀.symm (φ₀ (ι y))) u₁)
          (e₀.symmL ℝ (φ₀.symm (φ₀ (ι y))) u₂) = _
        rw [hinv₀ y hyK]
      refine ⟨y, rfl, ?_, ?_, ?_⟩
      · have hg0 : S.g (ι y) (e₀.symmL ℝ (ι y) v) (e₀.symmL ℝ (ι y) v) = 0 := by
          rwa [hmc] at hnull_c
        have hgT : S.g (ι y) (e₀.symmL ℝ (ι y) v) (S.timeOrientation (ι y)) = -1 := by
          rwa [hmc, hinv_e₀' y hyK] at hT_c
        have hne : e₀.symmL ℝ (ι y) v ≠ 0 := by
          intro h0; rw [h0, map_zero, zero_apply] at hgT; norm_num at hgT
        exact ⟨⟨hne, hg0⟩, by linarith⟩
      · intro _ w
        have hbase' := hK_base' y hyK
        have hw_eq : w = ∑ a,
          (bas'.repr (e'.continuousLinearMapAt ℝ y w) a) • e'.symmL ℝ y (bas' a) := by
          have h1 := (bas'.sum_repr (e'.continuousLinearMapAt ℝ y w)).symm
          have h2 := congrArg (e'.symmL ℝ y) h1
          have hinvw : e'.symmL ℝ y (e'.continuousLinearMapAt ℝ y w) = w := by
            rw [Trivialization.symmL_apply e' hbase',
              e'.continuousLinearMapAt_apply_of_mem ℝ hbase']
            exact e'.symm_apply_apply_mk hbase' w
          rw [hinvw, map_sum] at h2
          simp only [map_smul] at h2
          exact h2
        rw [hw_eq, map_sum, map_sum]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [map_smul, map_smul, smul_eq_mul]
        have ha0 := hnorm_c a
        rw [hDG_eq y hyK a, hmc, hinv_e₀' y hyK] at ha0
        rw [ha0, mul_zero]
      · rwa [hmc, hinv_e₀' y hyK] at hT_c
    · rintro p ⟨y', hp_proj', hp_null, hp_norm, hp_T⟩ ⟨y, hyK, hp_proj⟩
      have hmc (u₁ u₂ : E) : S.metricInCoord q₀ (φ₀ (ι y)) u₁ u₂ =
          S.g (ι y) (e₀.symmL ℝ (ι y) u₁) (e₀.symmL ℝ (ι y) u₂) := by
        rw [S.metricInCoord_apply]
        change S.g (φ₀.symm (φ₀ (ι y))) (e₀.symmL ℝ (φ₀.symm (φ₀ (ι y))) u₁)
          (e₀.symmL ℝ (φ₀.symm (φ₀ (ι y))) u₂) = _
        rw [hinv₀ y hyK]
      let v : E := e₀.continuousLinearMapAt ℝ (ι y) (hp_proj ▸ p.snd)
      have hv_sym : e₀.symmL ℝ (ι y) v = hp_proj ▸ p.snd := hinv_e₀' y hyK _
      have hψ_eq : ψ (y, v) = p := by
        dsimp only [ψ]; rw [hv_sym]
        refine TotalSpace.ext hp_proj.symm ?_
        have haux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z : TangentSpace I a₁), HEq (h ▸ z) z := by
          rintro _ _ rfl _; exact HEq.rfl
        exact haux hp_proj p.snd
      have hnull_y : S.IsFutureNull (ι y) (e₀.symmL ℝ (ι y) v) := by
        rw [hv_sym]
        have haux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z : TangentSpace I a₁),
            S.IsFutureNull a₁ z → S.IsFutureNull a₂ (h ▸ z) := by rintro _ _ rfl _ h; exact h
        exact haux hp_proj p.snd hp_null
      have hT_y : S.g (ι y) (e₀.symmL ℝ (ι y) v) (S.timeOrientation (ι y)) = -1 := by
        rw [hv_sym]
        have haux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z : TangentSpace I a₁),
            S.g a₁ z (S.timeOrientation a₁) = -1 → S.g a₂ (h ▸ z) (S.timeOrientation a₂) = -1 := by
          rintro _ _ rfl _ h; exact h
        exact haux hp_proj p.snd hp_T
      have hv_ball : v ∈ Metric.closedBall (0 : E) R₀ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_cases hv0 : v = 0
        · rw [hv0, norm_zero]; positivity
        · have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let u : E := ‖v‖⁻¹ • v
          have hu_sph : u ∈ Metric.sphere (0 : E) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hn_pos.ne']
          have hm_le : m₀ ≤ S.wickInner (ι y) (e₀.symmL ℝ (ι y) u) (e₀.symmL ℝ (ι y) u) := by
            rw [hW_eq y hyK u]; exact hz_m_min ⟨hyK, hu_sph⟩
          have hscale : S.wickInner (ι y) (e₀.symmL ℝ (ι y) u) (e₀.symmL ℝ (ι y) u) =
              ‖v‖⁻¹ ^ 2 * S.wickInner (ι y) (e₀.symmL ℝ (ι y) v) (e₀.symmL ℝ (ι y) v) := by
            dsimp only [u]
            rw [map_smul, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring
          have hwick_le := S.wickInner_le_of_isFutureCausal
            ⟨⟨hnull_y.1.1, hnull_y.1.2.le⟩, hnull_y.2⟩
          rw [S.symm (ι y) (S.timeOrientation (ι y)), hT_y] at hwick_le
          have hc_le := hc₀_le y hyK
          have hwick_le2 : S.wickInner (ι y) (e₀.symmL ℝ (ι y) v) (e₀.symmL ℝ (ι y) v) ≤ 2 / c₀ :=
            by
            have h1 : 2 *
              (-1 : ℝ) ^ 2 / (-S.g (ι y) (S.timeOrientation (ι y)) (S.timeOrientation (ι y))) ≤
              2 / c₀ := by
              rw [neg_one_sq, mul_one]
              exact div_le_div_of_nonneg_left zero_le_two hc₀_pos hc_le
            exact hwick_le.trans h1
          have hsq : ‖v‖ ^ 2 ≤ 2 / (c₀ * m₀) := by
            have h1 : m₀ * ‖v‖ ^ 2 ≤ S.wickInner (ι y) (e₀.symmL ℝ (ι y) v) (e₀.symmL ℝ (ι y) v) :=
              by
              rw [hscale] at hm_le
              have h2 := mul_le_mul_of_nonneg_right hm_le (sq_nonneg ‖v‖)
              have hcan : ‖v‖⁻¹ ^ 2 * S.wickInner (ι y) (e₀.symmL ℝ (ι y) v) (e₀.symmL ℝ (ι y) v) *
                ‖v‖ ^ 2 =
                  S.wickInner (ι y) (e₀.symmL ℝ (ι y) v) (e₀.symmL ℝ (ι y) v) := by
                field_simp [hn_pos.ne']
              rwa [hcan] at h2
            have h2 : m₀ * ‖v‖ ^ 2 ≤ 2 / c₀ := h1.trans hwick_le2
            rw [le_div_iff₀ (mul_pos hc₀_pos hm₀_pos)]
            have h3 := (le_div_iff₀ hc₀_pos).mp h2
            linarith
          have hle_sqrt : ‖v‖ ≤ Real.sqrt (2 / (c₀ * m₀)) := by
            rw [← Real.sqrt_sq hn_pos.le]
            exact Real.sqrt_le_sqrt hsq
          linarith
      refine ⟨(y, v), ⟨⟨hyK, hv_ball⟩, ?_, ?_, ?_⟩, hψ_eq⟩
      · rw [hmc]; exact hnull_y.1.2
      · rw [hmc]; dsimp only [T_c]; rw [hinv_e₀' y hyK, hinv_e₀' y hyK, ← hv_sym]; exact hT_y
      · intro a
        rw [hDG_eq y hyK a, hmc, hinv_e₀' y hyK, hinv_e₀' y hyK]
        have hy_eq : y' = y := hι_inj (hp_proj'.symm.trans hp_proj)
        subst hy_eq
        exact hp_norm hp_proj (e'.symmL ℝ y' (bas' a))
  choose K C hK_nhds hC_comp hC_sub hC_cov using hloc
  obtain ⟨s, -, hs_cov⟩ := isCompact_univ.elim_nhds_subcover K (fun y _ ↦ hK_nhds y)
  have hEq : S.normalizedNullNormal I' ι = ⋃ y ∈ s, C y := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun y _ ↦ hC_sub y)
    intro p hp
    have ⟨y, hy_proj, _⟩ := hp
    obtain ⟨y₀, hy₀_s, hy_K⟩ := mem_iUnion₂.mp (hs_cov (mem_univ y))
    exact mem_iUnion₂.mpr ⟨y₀, hy₀_s, hC_cov y₀ p hp ⟨y, hy_K, hy_proj⟩⟩
  rw [hEq]
  exact s.isCompact_biUnion fun y _ ↦ hC_comp y

/-- **Penrose's Singularity Theorem (1965).**
Let `M` be a connected, Hausdorff, second-countable smooth four-manifold with a spacetime structure
`S` satisfying the null convergence condition `S.NullConvergence`. If `M` has a noncompact Cauchy
hypersurface `C` and contains a closed trapped surface `ι : N → M` from a compact Hausdorff smooth
surface `N`, then `S` is future null geodesically incomplete. -/
theorem penrose_singularity_theorem
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [I.Boundaryless]
    (S : Spacetime I M) (hdimM : Module.finrank ℝ E = 4) (hric : S.NullConvergence)
    {C : Set M} (hC : S.IsCauchyHypersurface C) (hCnc : ¬ IsCompact C)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [T2Space N] (ι : N → M) (hι : S.IsClosedTrappedSurface I' ι) :
    S.IsFutureNullGeodesicallyIncomplete := by
  classical
  obtain ⟨hdimN, hI'_bd, hN_comp, hN_ne, hι_imm, hι_emb, htrapped⟩ := hι
  have : I'.Boundaryless := hI'_bd
  have : CompactSpace N := hN_comp
  have : Nonempty N := hN_ne
  by_contra hcomplete
  -- Completeness gives `[0, ∞) ⊆ S.geoDomain p` for every future null `p ∈ TM`.
  have hgeo_complete : ∀ p : TangentBundle I M, S.IsFutureNull p.proj p.snd →
      Ici (0 : ℝ) ⊆ S.geoDomain p := by
    intro p hp_null
    have hex : ∃ u : ℝ → TangentBundle I M, u 0 = p ∧ S.IsGeodesicVelocityCurveOn u (Ici 0) := by
      by_contra hno
      exact hcomplete ⟨p.proj, p.snd, hp_null, hno⟩
    obtain ⟨u, hu0, hu_geo⟩ := hex
    exact (S.Ici_subset_geoDomain_of_isGeodesicVelocityCurveOn hu0 hu_geo).1
  let N₁ : Set (TangentBundle I M) := S.normalizedNullNormal I' ι
  have hN₁_comp : IsCompact N₁ :=
    S.isCompact_normalizedNullNormal I' (by omega) hι_imm.1 hι_emb.injective
  -- Step 1: For every `p ∈ N₁`, find `b_p > 0` and open `U_p ∋ p` on which `maxGeo p' b_p ∈
  -- I⁺(range ι)`.
  have hfocus_open : ∀ p ∈ N₁, ∃ (b : ℝ) (U : Set (TangentBundle I M)),
      0 < b ∧ IsOpen U ∧ p ∈ U ∧
      ∀ p' ∈ U, (b, p') ∈ S.geoFlowDomain ∧
        (S.maxGeo p' b).proj ∈ S.chronologicalFuture (range ι) := by
    intro p hp
    obtain ⟨y, hp_proj, hp_null, hp_norm, _⟩ := hp
    have htr := htrapped y
    let k₀ : TangentSpace I (ι y) := hp_proj ▸ p.snd
    have hk₀_null : S.IsFutureNull (ι y) k₀ := by
      have haux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z : TangentSpace I a₁),
          S.IsFutureNull a₁ z → S.IsFutureNull a₂ (h ▸ z) := by rintro _ _ rfl _ h; exact h
      exact haux hp_proj p.snd hp_null
    have hk₀_norm : S.IsNormalAt I' ι y k₀ := hp_norm hp_proj
    obtain ⟨⟨K, hK⟩, ⟨e₁, e₂, hpair⟩, hθ_all⟩ := htr.2.2 k₀ hk₀_null hk₀_norm
    have hθ : S.expansionOnPair I' ι y K e₁ e₂ < 0 := hθ_all K hK e₁ e₂ hpair
    let b : ℝ := 2 / (-S.expansionOnPair I' ι y K e₁ e₂) + 1
    have hb_gt : 2 / (-S.expansionOnPair I' ι y K e₁ e₂) < b := by dsimp only [b]; linarith
    have hb_pos : 0 < b := lt_trans (div_pos two_pos (neg_pos.mpr hθ)) hb_gt
    have hp_eq : (⟨ι y, k₀⟩ : TangentBundle I M) = p := by
      refine TotalSpace.ext hp_proj.symm ?_
      have haux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z : TangentSpace I a₁), HEq (h ▸ z) z := by
        rintro _ _ rfl _; exact HEq.rfl
      exact haux hp_proj p.snd
    have hdom_p : Icc (0 : ℝ) b ⊆ S.geoDomain ⟨ι y, k₀⟩ := by
      rw [hp_eq]
      exact (Icc_subset_Ici_self).trans (hgeo_complete p hp_null)
    have hfut_p : (S.maxGeo p b).proj ∈ S.chronologicalFuture (range ι) := by
      rw [← hp_eq]
      exact S.mem_chronologicalFuture_of_neg_expansion I' hdimM hdimN hric hι_imm
        hk₀_null hk₀_norm hK hpair hθ hb_gt hdom_p
    have hmem_flow : (b, p) ∈ S.geoFlowDomain := hgeo_complete p hp_null hb_pos.le
    have hU_open : IsOpen {p' : TangentBundle I M |
        (b, p') ∈ S.geoFlowDomain ∧ (S.maxGeo p' b).proj ∈ S.chronologicalFuture (range ι)} := by
      have h1 : IsOpen {p' : TangentBundle I M | (b, p') ∈ S.geoFlowDomain} :=
        S.isOpen_geoFlowDomain.preimage (continuous_const.prodMk continuous_id)
      have hcont : ContinuousOn (fun p' : TangentBundle I M ↦ (S.maxGeo p' b).proj)
          {p' : TangentBundle I M | (b, p') ∈ S.geoFlowDomain} :=
        (S.contMDiffOn_maxGeo_proj.continuousOn).comp
          (continuous_const.prodMk continuous_id).continuousOn (fun p' hp' ↦ hp')
      have h2 := hcont.isOpen_inter_preimage h1 (S.isOpen_chronologicalFuture (range ι))
      have hEq_set : {p' : TangentBundle I M |
          (b, p') ∈ S.geoFlowDomain ∧ (S.maxGeo p' b).proj ∈ S.chronologicalFuture (range ι)} =
          {p' : TangentBundle I M | (b, p') ∈ S.geoFlowDomain} ∩
            (fun p' ↦ (S.maxGeo p' b).proj) ⁻¹' S.chronologicalFuture (range ι) := rfl
      rw [hEq_set]
      exact h2
    exact ⟨b, {p' | (b, p') ∈ S.geoFlowDomain ∧
      (S.maxGeo p' b).proj ∈ S.chronologicalFuture (range ι)},
      hb_pos, hU_open, ⟨hmem_flow, hfut_p⟩, fun _ hp' ↦ hp'⟩
  -- Step 2: Finite subcover of compact `N₁` gives a uniform cutoff `B > 0`.
  have hcov : N₁ ⊆ ⋃ p ∈ N₁,
      if hp : p ∈ N₁ then (hfocus_open p hp).choose_spec.choose else ∅ := fun p hp ↦
    mem_iUnion₂.mpr ⟨p, hp,
      by simp only [hp, ↓reduceDIte]; exact (hfocus_open p hp).choose_spec.choose_spec.2.2.1⟩
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hN₁_comp.elim_finite_subcover_image
    (fun p hp ↦
      by simp only [hp, ↓reduceDIte]; exact (hfocus_open p hp).choose_spec.choose_spec.2.1) hcov
  let sF : Finset (TangentBundle I M) := hF_fin.toFinset
  let b_of : TangentBundle I M → ℝ := fun p ↦
    if hp : p ∈ N₁ then (hfocus_open p hp).choose else 0
  have hb_nonneg : ∀ p ∈ sF, 0 ≤ b_of p := fun p hp ↦ by
    have hpN : p ∈ N₁ := hF_sub (hF_fin.mem_toFinset.mp hp)
    dsimp only [b_of]; simp only [hpN, ↓reduceDIte]
    exact (hfocus_open p hpN).choose_spec.choose_spec.1.le
  let B : ℝ := 1 + ∑ p ∈ sF, b_of p
  have hB_pos : 0 < B := by
    have hsum : 0 ≤ ∑ p ∈ sF, b_of p := Finset.sum_nonneg hb_nonneg
    dsimp only [B]; linarith
  have hpast_B : ∀ p ∈ N₁, ∀ t : ℝ, B ≤ t →
      (S.maxGeo p t).proj ∈ S.chronologicalFuture (range ι) := by
    intro p hp t htB
    obtain ⟨p₀, hp₀F, hp_U⟩ := mem_iUnion₂.mp (hF_cov hp)
    have hp₀N : p₀ ∈ N₁ := hF_sub hp₀F
    simp only [hp₀N, ↓reduceDIte] at hp_U
    have hspec := (hfocus_open p₀ hp₀N).choose_spec.choose_spec.2.2.2 p hp_U
    set b₀ : ℝ := (hfocus_open p₀ hp₀N).choose
    have hb₀_pos : 0 < b₀ := (hfocus_open p₀ hp₀N).choose_spec.choose_spec.1
    have hb₀_le_B : b₀ ≤ B := by
      have hp₀s : p₀ ∈ sF := hF_fin.mem_toFinset.mpr hp₀F
      have h1 : b_of p₀ ≤ ∑ q ∈ sF, b_of q := Finset.single_le_sum hb_nonneg hp₀s
      have h2 : b_of p₀ = b₀ := by dsimp only [b_of]; simp only [hp₀N, ↓reduceDIte]; rfl
      dsimp only [B]; linarith
    have hb₀_le_t : b₀ ≤ t := hb₀_le_B.trans htB
    obtain ⟨_, ⟨y₁, rfl⟩, hprec⟩ := hspec.2
    have hgeo_p : S.IsGeodesicVelocityCurveOn (S.maxGeo p) (Icc 0 t) :=
      (S.isGeodesicVelocityCurveOn_maxGeo p).mono
        (Icc_subset_Ici_self.trans (hgeo_complete p hp.choose_spec.2.1))
    have hnull_0 : S.IsFutureNull (S.maxGeo p 0).proj (S.maxGeo p 0).snd := by
      rw [S.maxGeo_zero]; exact hp.choose_spec.2.1
    have hnull_b₀ : S.IsFutureNull (S.maxGeo p b₀).proj (S.maxGeo p b₀).snd :=
      S.isFutureNull_of_isGeodesicVelocityCurveOn (lt_of_lt_of_le hb₀_pos hb₀_le_t)
        hgeo_p hnull_0 ⟨hb₀_pos.le, hb₀_le_t⟩
    have hprec_t := S.pushUp_along_futureNullGeodesic hb₀_le_t
      (hgeo_p.mono fun r hr ↦ ⟨hb₀_pos.le.trans hr.1, hr.2⟩) hnull_b₀ hprec
    exact ⟨ι y₁, mem_range_self y₁, hprec_t⟩
  -- Step 3: Cover `frontier (I⁺(range ι))` by the compact image of `Icc 0 B ×ˢ N₁` under `maxGeo`.
  have hfr_sub : frontier (S.chronologicalFuture (range ι)) ⊆
      (fun x : ℝ × TangentBundle I M ↦ (S.maxGeo x.2 x.1).proj) '' (Icc 0 B ×ˢ N₁) := by
    intro r hr
    have hr_not_fut : r ∉ S.chronologicalFuture (range ι) := by
      have h1 := hr.2
      rwa [(S.isOpen_chronologicalFuture (range ι)).interior_eq] at h1
    by_cases hr_in : r ∈ range ι
    · obtain ⟨y, rfl⟩ := hr_in
      obtain ⟨k, hk_null, hk_norm⟩ := (htrapped y).2.1
      let c : ℝ := (-S.g (ι y) k (S.timeOrientation (ι y)))⁻¹
      have hc_pos : 0 < c := inv_pos.mpr (neg_pos.mpr hk_null.2)
      let p : TangentBundle I M := ⟨ι y, c • k⟩
      have hp_N₁ : p ∈ N₁ := by
        refine ⟨y, rfl, S.isFutureNull_smul hc_pos hk_null, fun _ w ↦ ?_, ?_⟩
        · change S.g (ι y) (c • k) (mfderiv I' I ι y w) = 0
          rw [map_smul, smul_apply, smul_eq_mul, hk_norm w, mul_zero]
        · change S.g (ι y) (c • k) (S.timeOrientation (ι y)) = -1
          rw [map_smul, smul_apply, smul_eq_mul]
          dsimp only [c]
          have hne : S.g (ι y) k (S.timeOrientation (ι y)) ≠ 0 := hk_null.2.ne
          field_simp [hne]
      refine ⟨(0, p), ⟨⟨le_rfl, hB_pos.le⟩, hp_N₁⟩, ?_⟩
      change (S.maxGeo p 0).proj = ι y
      rw [S.maxGeo_zero]
    · obtain ⟨u, b, hb_pos, hu_geo, ⟨y, hy_eq⟩, hub_eq, hu0_null, hu_not_fut⟩ :=
        S.exists_achronal_null_geodesic_of_mem_frontier hC
          (isCompact_range hι_imm.1.continuous) hr hr_in
      have hu0_proj : (u 0).proj = ι y := hy_eq.symm
      have hu0_norm : S.IsNormalAt I' ι y (hu0_proj ▸ (u 0).snd) :=
        S.isNormalAt_of_achronal_null_geodesic hι_imm.1 hb_pos hu_geo hu0_null hu0_proj
          (hu_not_fut b ⟨hb_pos.le, le_rfl⟩)
      let c : ℝ := (-S.g (u 0).proj (u 0).snd (S.timeOrientation (u 0).proj))⁻¹
      have hc_pos : 0 < c := inv_pos.mpr (neg_pos.mpr hu0_null.2)
      let p : TangentBundle I M := ⟨(u 0).proj, c • (u 0).snd⟩
      have hp_N₁ : p ∈ N₁ := by
        refine ⟨y, hu0_proj, S.isFutureNull_smul hc_pos hu0_null, fun h w ↦ ?_, ?_⟩
        · have haux : ∀ {a₁ a₂ : M} (h1 : a₁ = a₂) (z : TangentSpace I a₁) (ξ : TangentSpace I a₂),
              S.g a₂ (h1 ▸ z) ξ = 0 → S.g a₂ (h1 ▸ (c • z)) ξ = 0 := by
            rintro _ _ rfl _ _ h0; rw [map_smul, smul_apply, smul_eq_mul, h0, mul_zero]
          exact haux h (u 0).snd (mfderiv I' I ι y w) (hu0_norm w)
        · change S.g (u 0).proj (c • (u 0).snd) (S.timeOrientation (u 0).proj) = -1
          rw [map_smul, smul_apply, smul_eq_mul]
          dsimp only [c]
          have hne : S.g (u 0).proj (u 0).snd (S.timeOrientation (u 0).proj) ≠ 0 := hu0_null.2.ne
          field_simp [hne]
      let t : ℝ := b / c
      have ht_pos : 0 < t := div_pos hb_pos hc_pos
      have hcb : c * t = b := mul_div_cancel₀ b hc_pos.ne'
      have hb_dom : b ∈ S.geoDomain (u 0) := hgeo_complete (u 0) hu0_null hb_pos.le
      have hsm := (S.maxGeo_smul (u 0) c t (by rwa [hcb])).2
      have huniq : S.maxGeo (u 0) b = u b := by
        have hgeo_m : S.IsGeodesicVelocityCurveOn (S.maxGeo (u 0)) (Icc 0 b) :=
          (S.isGeodesicVelocityCurveOn_maxGeo (u 0)).mono
            (Icc_subset_Ici_self.trans (hgeo_complete (u 0) hu0_null))
        exact S.isGeodesicVelocityCurveOn_unique isPreconnected_Icc (uniqueDiffOn_Icc hb_pos)
          hgeo_m hu_geo ⟨le_rfl, hb_pos.le⟩ (S.maxGeo_zero (u 0)) ⟨hb_pos.le, le_rfl⟩
      have hpt_r : (S.maxGeo p t).proj = r := by
        change (S.maxGeo ⟨(u 0).proj, c • (u 0).snd⟩ t).proj = r
        rw [hsm, hcb, huniq, hub_eq]
      have ht_le_B : t ≤ B := by
        by_contra hgt
        push Not at hgt
        have hfut := hpast_B p hp_N₁ t hgt.le
        rw [hpt_r] at hfut
        exact hr_not_fut hfut
      exact ⟨(t, p), ⟨⟨ht_pos.le, ht_le_B⟩, hp_N₁⟩, hpt_r⟩
  -- Step 4: Compactness of `frontier (I⁺(range ι))` contradicts
  -- `not_isCompact_frontier_chronologicalFuture`.
  have hsub_flow : Icc (0 : ℝ) B ×ˢ N₁ ⊆ S.geoFlowDomain := fun x hx ↦
    hgeo_complete x.2 hx.2.choose_spec.2.1 hx.1.1
  have himg_comp : IsCompact
      ((fun x : ℝ × TangentBundle I M ↦ (S.maxGeo x.2 x.1).proj) '' (Icc 0 B ×ˢ N₁)) :=
    (isCompact_Icc.prod hN₁_comp).image_of_continuousOn
      (S.contMDiffOn_maxGeo_proj.continuousOn.mono hsub_flow)
  have hfr_comp : IsCompact (frontier (S.chronologicalFuture (range ι))) :=
    himg_comp.of_isClosed_subset isClosed_frontier hfr_sub
  exact (S.not_isCompact_frontier_chronologicalFuture hC hCnc
    (isCompact_range hι_imm.1.continuous) (range_nonempty ι)).2 hfr_comp

end Spacetime

end Lorentzian
