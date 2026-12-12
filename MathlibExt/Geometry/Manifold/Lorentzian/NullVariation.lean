/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.GlobalHyperbolicity
public import MathlibExt.Geometry.Manifold.Lorentzian.TrappedSurface

/-!
# First and second variation of null geodesics

This file proves the two variational obstructions to achronality of a future-directed null geodesic
emanating from a smooth submanifold `ι : N → M`:

- `Lorentzian.Spacetime.isNormalAt_of_achronal_null_geodesic`: **First variation orthogonality.** If
  a future null geodesic `u` on `[0, b]` (`b > 0`) starts at `ι y` and its endpoint `(u b).proj`
  does not lie in `I⁺(range ι)`, then its initial velocity `(u 0).snd` must be `g`-orthogonal to
  `dι_y(T_y N)`.
- `Lorentzian.Spacetime.mem_chronologicalFuture_of_focal_point`: **Focal point breaks achronality.**
  If a `C^∞` 1-parameter variation of `ι`-normal future null geodesics around `u` has vanishing
  variation field at an interior parameter `t₁ ∈ (0, b)` (`J(t₁) = 0`) with covariant velocity
  `D_t J(t₁)` not proportional to `u'(t₁)`, then `(u b).proj ∈ I⁺(range ι)`.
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

/-! ### 1. Spacelike orthogonality, coordinate metric differentiation,
  and symmetric Whitehead `quad` -/

/-- Any tangent vector orthogonal to a future null vector `k` and not a scalar multiple of `k`
is strictly spacelike (`0 < g v v`). -/
lemma g_pos_of_g_futureNull_eq_zero {S : Spacetime I M} {x : M} {k v : TangentSpace I x}
    (hk : S.IsFutureNull x k) (hvk : S.g x v k = 0) (hnot : ∀ c : ℝ, v ≠ c • k) :
    0 < S.g x v v := by
  by_contra hle; push Not at hle
  have hv_ne : v ≠ 0 := by simpa using hnot 0
  have hv_caus : S.IsCausal x v := ⟨hv_ne, hle⟩
  rcases S.isFutureCausal_or_neg hv_caus with hfc | hfc_neg
  · obtain ⟨_, c, _, hce⟩ := (S.g_futureCausal_eq_zero_iff hk.isFutureCausal hfc).mp
      (by rw [S.symm]; exact hvk)
    exact hnot c hce
  · have h0 : S.g x k (-v) = 0 := by rw [map_neg, S.symm, hvk, neg_zero]
    obtain ⟨_, c, _, hce⟩ := (S.g_futureCausal_eq_zero_iff hk.isFutureCausal hfc_neg).mp h0
    exact hnot (-c) (by rw [neg_smul, ← hce, neg_neg])

/-- Coordinate metric derivative rule: along differentiable coordinate curves `β, A, B : ℝ → E`
with `β r₀ = z₀ ∈ (extChartAt I q).target`,
`d/dr|_{r₀} G(β r)(A r, B r) = G(z₀)(A' + Γ(z₀)(β', A r₀), B r₀) + G(z₀)(A r₀, B' + Γ(z₀)(β', B
r₀))`. -/
lemma hasDerivAt_metricInCoord [I.Boundaryless] {S : Spacetime I M} {q : M}
    {z₀ : E} {β A B : ℝ → E} {r₀ : ℝ} {β' A' B' : E}
    (hz₀ : z₀ ∈ (extChartAt I q).target) (hβ0 : β r₀ = z₀)
    (hβ : HasDerivAt β β' r₀) (hA : HasDerivAt A A' r₀) (hB : HasDerivAt B B' r₀) :
    HasDerivAt (fun r ↦ S.metricInCoord q (β r) (A r) (B r))
      (S.metricInCoord q z₀ (A' + S.christoffel q z₀ β' (A r₀)) (B r₀) +
        S.metricInCoord q z₀ (A r₀) (B' + S.christoffel q z₀ β' (B r₀))) r₀ := by
  let bas := Module.finBasis ℝ E
  have hexp (z u w : E) : S.metricInCoord q z u w =
      ∑ i, ∑ j, (bas.repr u i * bas.repr w j) * S.metricInCoord q z (bas i) (bas j) := by
    conv_lhs => rw [← bas.sum_repr u, ← bas.sum_repr w]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hEq : (fun r ↦ S.metricInCoord q (β r) (A r) (B r)) =
      fun r ↦ ∑ i, ∑ j, (bas.repr (A r) i * bas.repr (B r) j) *
        S.metricInCoord q (β r) (bas i) (bas j) := funext fun r ↦ hexp _ _ _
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
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hreR (u₁ u₂ : E) : ∑ i, ∑ j, (bas.repr u₁ i * bas.repr u₂ j) *
      S.metricInCoord q z₀ (bas i) (S.christoffel q z₀ β' (bas j)) =
      S.metricInCoord q z₀ u₁ (S.christoffel q z₀ β' u₂) := by
    conv_rhs => rw [← bas.sum_repr u₁, ← bas.sum_repr u₂]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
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
  rw [hdist, ← hexp z₀ A' (B r₀), ← hexp z₀ (A r₀) B', hreL, hreR]
  simp only [map_add, add_apply]
  ring

/-- For any geodesic `S.maxGeo p` and any `t ∈ S.geoDomain p`, the squared norm `g(u t, u t)`
equals the initial value `g(p.snd, p.snd)`. -/
lemma g_maxGeo_const [T2Space M] [I.Boundaryless] {S : Spacetime I M}
    (p : TangentBundle I M) {t : ℝ} (ht : t ∈ S.geoDomain p) :
    S.g (S.maxGeo p t).proj (S.maxGeo p t).snd (S.maxGeo p t).snd = S.g p.proj p.snd p.snd := by
  have h0_eq : S.g (S.maxGeo p 0).proj (S.maxGeo p 0).snd (S.maxGeo p 0).snd =
    S.g p.proj p.snd p.snd := by
    have aux : ∀ {a₁ a₂ : TangentBundle I M}, a₁ = a₂ →
      S.g a₁.proj a₁.snd a₁.snd = S.g a₂.proj a₂.snd a₂.snd := by
      rintro _ _ rfl; rfl
    exact aux (S.maxGeo_zero p)
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hsub : Icc t 0 ⊆ S.geoDomain p := fun r hr ↦
      (S.ordConnected_geoDomain p).out ht (S.zero_mem_geoDomain p) hr
    have h := S.g_const_of_isGeodesicVelocityCurveOn hlt
      ((S.isGeodesicVelocityCurveOn_maxGeo p).mono hsub) ⟨hlt.le, le_rfl⟩
    exact h.symm.trans h0_eq
  · exact h0_eq
  · have hsub : Icc 0 t ⊆ S.geoDomain p := fun r hr ↦
      (S.ordConnected_geoDomain p).out (S.zero_mem_geoDomain p) ht hr
    have h := S.g_const_of_isGeodesicVelocityCurveOn hgt
      ((S.isGeodesicVelocityCurveOn_maxGeo p).mono hsub) ⟨hgt.le, le_rfl⟩
    exact h.trans h0_eq

private lemma hasDerivAt_prodMk {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : ℝ → E₁} {g : ℝ → E₂} {f' : E₁} {g' : E₂}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x ↦ (f x, g x)) (f', g') t :=
  hf.prodMk hg

omit [FiniteDimensional ℝ E] in
/-- Partial derivatives and Schwarz mixed-partial symmetry for a `C^∞` map `α : ℝ × ℝ → E` at
`(s, t)`. -/
private lemma contDiffAt_prod_partials {α : ℝ × ℝ → E} {s t : ℝ} (hα : ContDiffAt ℝ ∞ α (s, t)) :
    let αs : ℝ × ℝ → E := fun p ↦ deriv (fun s' ↦ α (s', p.2)) p.1
    let αt : ℝ × ℝ → E := fun p ↦ deriv (fun t' ↦ α (p.1, t')) p.2
    HasDerivAt (fun s' ↦ α (s', t)) (αs (s, t)) s ∧
    HasDerivAt (fun t' ↦ α (s, t')) (αt (s, t)) t ∧
    HasDerivAt (fun t' ↦ αs (s, t')) (fderiv ℝ (fderiv ℝ α) (s, t) (0, 1) (1, 0)) t ∧
    HasDerivAt (fun s' ↦ αt (s', t)) (fderiv ℝ (fderiv ℝ α) (s, t) (0, 1) (1, 0)) s ∧
    HasDerivAt (fun s' ↦ αs (s', t)) (fderiv ℝ (fderiv ℝ α) (s, t) (1, 0) (1, 0)) s := by
  intro αs αt
  have hps : HasDerivAt (fun s' : ℝ ↦ (s', t)) ((1, 0) : ℝ × ℝ) s :=
    hasDerivAt_prodMk (hasDerivAt_id s) (hasDerivAt_const s t)
  have hpt : HasDerivAt (fun t' : ℝ ↦ (s, t')) ((0, 1) : ℝ × ℝ) t :=
    hasDerivAt_prodMk (hasDerivAt_const t s) (hasDerivAt_id t)
  have hd : DifferentiableAt ℝ α (s, t) := hα.differentiableAt (by simp)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt s hps
  have h2 := hd.hasFDerivAt.comp_hasDerivAt t hpt
  have h1eq : αs (s, t) = fderiv ℝ α (s, t) (1, 0) := h1.deriv
  have h2eq : αt (s, t) = fderiv ℝ α (s, t) (0, 1) := h2.deriv
  have hα2 : ContDiffAt ℝ 2 α (s, t) := hα.of_le (by simp)
  have hDF_d : DifferentiableAt ℝ (fderiv ℝ α) (s, t) :=
    (hα2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hschwarz : fderiv ℝ (fderiv ℝ α) (s, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ α) (s, t) (1, 0) (0, 1) :=
    (hα2.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hα1_ev : ∀ᶠ p in 𝓝 (s, t), DifferentiableAt ℝ α p :=
    ((hα.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h ↦ h.differentiableAt (by simp)
  have hαs_ev_t : (fun t' ↦ αs (s, t')) =ᶠ[𝓝 t] fun t' ↦ fderiv ℝ α (s, t') (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hα1_ev] with t' ht'
    exact (ht'.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_prodMk (hasDerivAt_id s) (hasDerivAt_const s t'))).deriv
  have hαs_ev_s : (fun s' ↦ αs (s', t)) =ᶠ[𝓝 s] fun s' ↦ fderiv ℝ α (s', t) (1, 0) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hα1_ev] with s' hs'
    exact (hs'.hasFDerivAt.comp_hasDerivAt s'
      (hasDerivAt_prodMk (hasDerivAt_id s') (hasDerivAt_const s' t))).deriv
  have hαt_ev_s : (fun s' ↦ αt (s', t)) =ᶠ[𝓝 s] fun s' ↦ fderiv ℝ α (s', t) (0, 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hα1_ev] with s' hs'
    exact (hs'.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_prodMk (hasDerivAt_const t s') (hasDerivAt_id t))).deriv
  have hDF_t : HasDerivAt (fun t' ↦ fderiv ℝ α (s, t')) (fderiv ℝ (fderiv ℝ α) (s, t) (0, 1)) t :=
    hDF_d.hasFDerivAt.comp_hasDerivAt t hpt
  have hDF_s : HasDerivAt (fun s' ↦ fderiv ℝ α (s', t)) (fderiv ℝ (fderiv ℝ α) (s, t) (1, 0)) s :=
    hDF_d.hasFDerivAt.comp_hasDerivAt s hps
  have hd_st : HasDerivAt (fun t' ↦ fderiv ℝ α (s, t') (1, 0))
      (fderiv ℝ (fderiv ℝ α) (s, t) (0, 1) (1, 0)) t :=
    (ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hDF_t
  have hd_ts : HasDerivAt (fun s' ↦ fderiv ℝ α (s', t) (0, 1))
      (fderiv ℝ (fderiv ℝ α) (s, t) (1, 0) (0, 1)) s :=
    (ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hDF_s
  have hd_ss : HasDerivAt (fun s' ↦ fderiv ℝ α (s', t) (1, 0))
      (fderiv ℝ (fderiv ℝ α) (s, t) (1, 0) (1, 0)) s :=
    (ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hDF_s
  have hd_ts' : HasDerivAt (fun s' ↦ fderiv ℝ α (s', t) (0, 1))
      (fderiv ℝ (fderiv ℝ α) (s, t) (0, 1) (1, 0)) s := by
    rw [hschwarz]; exact hd_ts
  refine ⟨by rw [h1eq]; exact h1, by rw [h2eq]; exact h2,
    hd_st.congr_of_eventuallyEq hαs_ev_t,
    hd_ts'.congr_of_eventuallyEq hαt_ev_s,
    hd_ss.congr_of_eventuallyEq hαs_ev_s⟩

/-- Reversing the Whitehead radial geodesic from `y` to `x` when its arrival velocity lies in
`ball 0 W.δVel`: `W.log x y = -(W.Φ 1 (y, W.log y x)).2` and `W.quad x y = W.quad y x`. -/
lemma WhiteheadNbhd.radialGeoVel_reverse [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {q : M} (W : S.WhiteheadNbhd q) {x y : E}
    (hx : x ∈ W.coordSet) (hy : y ∈ W.coordSet)
    (hrev : -(W.Φ 1 (y, W.log y x)).2 ∈ ball (0 : E) W.δVel) :
    W.log x y = -(W.Φ 1 (y, W.log y x)).2 ∧ W.quad x y = W.quad y x := by
  let φ := extChartAt I q
  let e := trivializationAt E (TangentSpace I) q
  set v : E := -(W.Φ 1 (y, W.log y x)).2
  have hzy : (y, W.log y x) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel :=
    ⟨W.eucBall_subset hy, W.log_mem_ball y x hy hx⟩
  have hzx : (x, v) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel := ⟨W.eucBall_subset hx, hrev⟩
  have hgeo_yx := W.isGeodesicVelocityCurveOn_radialGeoVel hy hx
  -- Reversed geodesic `r ↦ W.radialGeoVel y x (1 - r)` on `[0, 1]`.
  have hrev_geo : S.IsGeodesicVelocityCurveOn
      (fun t ↦ (⟨(W.radialGeoVel y x (1 - t)).proj, -(W.radialGeoVel y x (1 - t)).snd⟩ :
        TangentBundle I M)) (Icc 0 1) := by
    have h1 := S.isGeodesicVelocityCurveOn_comp_affine hgeo_yx (-1) 1
    have hsub : Icc (0 : ℝ) 1 ⊆ (fun t ↦ (-1 : ℝ) * t + 1) ⁻¹' Icc 0 1 := fun t ht ↦ by
      change (-1 : ℝ) * t + 1 ∈ Icc 0 1; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 := h1.mono hsub
    have hEq : (fun t ↦ (⟨(W.radialGeoVel y x ((-1 : ℝ) * t + 1)).proj,
        (-1 : ℝ) • (W.radialGeoVel y x ((-1 : ℝ) * t + 1)).snd⟩ : TangentBundle I M)) =
        fun t ↦ (⟨(W.radialGeoVel y x (1 - t)).proj, -(W.radialGeoVel y x (1 - t)).snd⟩ :
          TangentBundle I M) := by
      funext t; rw [show (-1 : ℝ) * t + 1 = 1 - t by ring, neg_one_smul]
    rwa [hEq] at h2
  -- Geodesic `r ↦ W.Φ r (x, v)` on `[0, 1]`.
  have hgeo_xv : S.IsGeodesicVelocityCurveOn
      (fun t ↦ (⟨φ.symm (W.Φ t (x, v)).1, e.symmL ℝ (φ.symm (W.Φ t (x, v)).1) (W.Φ t (x, v)).2⟩ :
        TangentBundle I M)) (Icc 0 1) := by
    have hsrc : ∀ t ∈ Icc (0 : ℝ) 1, φ.symm (W.Φ t (x, v)).1 ∈ (chartAt H q).source := fun t ht ↦ by
      simpa [φ, extChartAt_source] using φ.map_target
        (W.Φ_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ hzx).1
    rw [S.isGeodesicVelocityCurveOn_iff_coord (uniqueDiffOn_Icc zero_lt_one) hsrc]
    have hα_eq : ∀ t ∈ Icc (0 : ℝ) 1, φ (φ.symm (W.Φ t (x, v)).1) = (W.Φ t (x, v)).1 := fun t ht ↦
      φ.right_inv (W.Φ_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ hzx).1
    have hv_eq : ∀ t ∈ Icc (0 : ℝ) 1,
        e.continuousLinearMapAt ℝ (φ.symm (W.Φ t (x, v)).1)
          (e.symmL ℝ (φ.symm (W.Φ t (x, v)).1) (W.Φ t (x, v)).2) = (W.Φ t (x, v)).2 := fun t ht ↦ by
      have hbase : φ.symm (W.Φ t (x, v)).1 ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc t ht
      rw [Trivialization.symmL_apply e hbase, e.continuousLinearMapAt_apply_of_mem ℝ hbase,
        e.apply_mk_symm hbase]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t
        (W.Φ_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ hzx).2).hasDerivWithinAt.congr
        (fun s hs ↦ hα_eq s hs) (hα_eq t ht)).congr_deriv (hv_eq t ht).symm
    · refine (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t
        (W.Φ_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ hzx).2).hasDerivWithinAt.congr
        (fun s hs ↦ hv_eq s hs) (hv_eq t ht)).congr_deriv ?_
      change -S.christoffel q (W.Φ t (x, v)).1 (W.Φ t (x, v)).2 (W.Φ t (x, v)).2 =
        -S.christoffel q (φ (φ.symm (W.Φ t (x, v)).1))
          (e.continuousLinearMapAt ℝ (φ.symm (W.Φ t (x, v)).1)
            (e.symmL ℝ (φ.symm (W.Φ t (x, v)).1) (W.Φ t (x, v)).2))
          (e.continuousLinearMapAt ℝ (φ.symm (W.Φ t (x, v)).1)
            (e.symmL ℝ (φ.symm (W.Φ t (x, v)).1) (W.Φ t (x, v)).2))
      rw [hα_eq t ht, hv_eq t ht]
  have hmatch0 : (⟨φ.symm (W.Φ 0 (x, v)).1, e.symmL ℝ (φ.symm (W.Φ 0 (x, v)).1) (W.Φ 0 (x, v)).2⟩ :
      TangentBundle I M) =
      ⟨(W.radialGeoVel y x (1 - 0)).proj, -(W.radialGeoVel y x (1 - 0)).snd⟩ := by
    rw [W.Φ_zero _ hzx, sub_zero]
    dsimp only [WhiteheadNbhd.radialGeoVel]
    rw [W.exp_log y x hy hx]
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    exact map_neg (e.symmL ℝ (φ.symm x)) (W.Φ 1 (y, W.log y x)).2
  have hEq1 := congrArg TotalSpace.proj
    (S.isGeodesicVelocityCurveOn_unique isPreconnected_Icc (uniqueDiffOn_Icc zero_lt_one)
      hgeo_xv hrev_geo ⟨le_rfl, zero_le_one⟩ hmatch0 ⟨zero_le_one, le_rfl⟩)
  dsimp only [WhiteheadNbhd.radialGeoVel] at hEq1
  rw [sub_self, W.Φ_zero _ hzy] at hEq1
  have hΦ1_eq : (W.Φ 1 (x, v)).1 = y := by
    have h1 := congrArg φ hEq1
    have hxt := (W.Φ_ode 1 ⟨by norm_num, by norm_num⟩ _ hzx).1
    rwa [φ.right_inv hxt, φ.right_inv (W.coordSet_subset_target hy)] at h1
  have hlog_eq : W.log x y = v := by
    have h := W.log_exp x v hx hrev (by rwa [hΦ1_eq])
    rwa [hΦ1_eq] at h
  refine ⟨hlog_eq, ?_⟩
  have hconst := S.g_const_of_isGeodesicVelocityCurveOn zero_lt_one hgeo_yx ⟨zero_le_one, le_rfl⟩
  dsimp only [WhiteheadNbhd.radialGeoVel] at hconst
  rw [W.Φ_zero _ hzy, W.exp_log y x hy hx] at hconst
  dsimp only [WhiteheadNbhd.quad]
  rw [hlog_eq]
  change S.g (φ.symm x) (e.symmL ℝ (φ.symm x) v) (e.symmL ℝ (φ.symm x) v) =
    S.g (φ.symm y) (e.symmL ℝ (φ.symm y) (W.log y x)) (e.symmL ℝ (φ.symm y) (W.log y x))
  dsimp only [v]
  simp only [map_neg, neg_apply, neg_neg]
  exact hconst

/-- Near the center `φ q` of a Whitehead neighborhood `W`, the reverse-velocity ball condition
`-(W.Φ 1 (y, W.log y x)).2 ∈ ball 0 W.δVel` holds on an open ball `ball (φ q) r_sym`. -/
lemma WhiteheadNbhd.exists_reverse_ball [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {q : M} (W : S.WhiteheadNbhd q) :
    ∃ r_sym : ℝ, 0 < r_sym ∧ ball (extChartAt I q q) r_sym ⊆ W.coordSet ∧
      ∀ x ∈ ball (extChartAt I q q) r_sym, ∀ y ∈ ball (extChartAt I q q) r_sym,
        -(W.Φ 1 (y, W.log y x)).2 ∈ ball (0 : E) W.δVel := by
  set x₀ : E := extChartAt I q q
  have hx₀ : x₀ ∈ W.coordSet := W.center_mem_coordSet
  have hlog0 : W.log x₀ x₀ = 0 := by
    have h0 : (W.Φ 1 (x₀, 0)).1 = x₀ := by
      have hsc := (W.Φ_scale x₀ (W.eucBall_subset hx₀) 0 (mem_ball_self W.hδVel)
        0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
      simpa [W.Φ_zero (x₀, 0) ⟨W.eucBall_subset hx₀, mem_ball_self W.hδVel⟩] using hsc
    have h := W.log_exp x₀ 0 hx₀ (mem_ball_self W.hδVel) (by rwa [h0])
    rwa [h0] at h
  have hΦ0 : (W.Φ 1 (x₀, 0)).2 = 0 := by
    have hsc := (W.Φ_scale x₀ (W.eucBall_subset hx₀) 0 (mem_ball_self W.hδVel)
      0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).2
    simpa using hsc
  have hΦ1_c : ContinuousAt (fun p : E × E ↦ -(W.Φ 1 p).2) (x₀, 0) := by
    have hsm : ContDiffOn ℝ ∞ (fun p : E × E ↦
      -(W.Φ 1 p).2) (ball x₀ W.rBall ×ˢ ball (0 : E) W.δVel) :=
      (contDiff_snd.comp_contDiffOn (W.Φ_contDiff.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun p hp ↦ ⟨⟨by norm_num, by norm_num⟩, hp⟩))).neg
    exact (hsm.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self W.hrBall, mem_ball_self W.hδVel⟩)).continuousAt
  have hlog_c : ContinuousAt (fun p : E × E ↦ (p.1, W.log p.1 p.2)) (x₀, x₀) :=
    continuousAt_fst.prodMk (W.log_contDiff.continuousOn.continuousAt
      ((W.isOpen_coordSet.prod W.isOpen_coordSet).mem_nhds ⟨hx₀, hx₀⟩))
  have hΦ1_c' : ContinuousAt (fun p : E × E ↦ -(W.Φ 1 p).2) (x₀, W.log x₀ x₀) := by
    rw [hlog0]; exact hΦ1_c
  have hΨ_cont : ContinuousAt (fun p : E × E ↦ -(W.Φ 1 (p.1, W.log p.1 p.2)).2) (x₀, x₀) :=
    ContinuousAt.comp (g := fun p : E × E ↦ -(W.Φ 1 p).2) (f :=
      fun p : E × E ↦ (p.1, W.log p.1 p.2))
      hΦ1_c' hlog_c
  have hmem : {p : E × E | -(W.Φ 1 (p.1, W.log p.1 p.2)).2 ∈ ball (0 : E) W.δVel} ∈ 𝓝 (x₀, x₀) := by
    have hb : ball (0 : E) W.δVel ∈ 𝓝 (-(W.Φ 1 (x₀, W.log x₀ x₀)).2) := by
      rw [hlog0, hΦ0, neg_zero]; exact isOpen_ball.mem_nhds (mem_ball_self W.hδVel)
    exact hΨ_cont.eventually hb
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := hmem
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r₂, hr₂, hr₂sub⟩ := Metric.mem_nhds_iff.mp hU₂
  obtain ⟨r₃, hr₃, hr₃sub⟩ := Metric.mem_nhds_iff.mp (W.isOpen_coordSet.mem_nhds hx₀)
  have hle1 : min r₁ (min r₂ r₃) ≤ r₁ := min_le_left _ _
  have hle2 : min r₁ (min r₂ r₃) ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hle3 : min r₁ (min r₂ r₃) ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃),
    (ball_subset_ball hle3).trans hr₃sub, fun x hx y hy ↦ ?_⟩
  have hp : (y, x) ∈ U₁ ×ˢ U₂ :=
    ⟨hr₁sub (ball_subset_ball hle1 hy), hr₂sub (ball_subset_ball hle2 hx)⟩
  exact hUsub hp

/-- Elementary 1D second-derivative sign test: if `f 0 = 0`, `f' 0 = 0`, and `f'' 0 < 0`, then
`f s < 0` for all sufficiently small `s > 0`. -/
private lemma eventually_neg_of_hasDerivAt_zero_neg {f f' : ℝ → ℝ} {c : ℝ}
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (hc : c < 0)
    (hf : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (f' s) s) (hf' : HasDerivAt f' c 0) :
    ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), f s < 0 := by
  have hf'_neg : ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), f' r < 0 := by
    have hsub : Ioi (0 : ℝ) ⊆ univ \ {0} := fun r hr ↦ ⟨mem_univ r, hr.ne'⟩
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hf'.hasDerivWithinAt).mono_left
      (nhdsWithin_mono 0 hsub)
    filter_upwards [htend.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with r hr hr0
    rw [slope_def_field, hf'0, sub_zero, sub_zero, div_lt_iff₀ hr0, zero_mul] at hr
    exact hr
  have hf_mem : {s : ℝ | HasDerivAt f (f' s) s} ∈ 𝓝 (0 : ℝ) := hf
  rw [Metric.mem_nhds_iff] at hf_mem
  obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := hf_mem
  have hf'_mem : {r : ℝ | f' r < 0} ∈ 𝓝[Ioi (0 : ℝ)] (0 : ℝ) := hf'_neg
  rw [Metric.mem_nhdsWithin_iff] at hf'_mem
  obtain ⟨δ₂, hδ₂, hδ₂sub⟩ := hf'_mem
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hmem : {s : ℝ | f s < 0} ∈ 𝓝[Ioi (0 : ℝ)] (0 : ℝ) := by
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨δ, hδ, fun s ⟨hsb, hs0⟩ ↦ ?_⟩
    have hs_lt : s < δ := by
      have : |s| < δ := by simpa [mem_ball, Real.dist_eq] using hsb
      rwa [abs_of_pos hs0] at this
    have hhd : ∀ r ∈ Icc (0 : ℝ) s, HasDerivAt f (f' r) r := fun r hr ↦
      hδ₁sub (by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        exact (hr.2.trans_lt hs_lt).trans_le (min_le_left _ _))
    obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope f hs0
      (fun r hr ↦ (hhd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hhd r ⟨hr.1.le, hr.2.le⟩).differentiableAt.differentiableWithinAt)
    have hξ_neg : f' ξ < 0 := hδ₂sub ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hξ.1]
      exact (hξ.2.trans hs_lt).trans_le (min_le_right _ _), hξ.1⟩
    rw [(hhd ξ ⟨hξ.1.le, hξ.2.le⟩).deriv, hf0, sub_zero, sub_zero] at hmv
    have : f s / s < 0 := hmv ▸ hξ_neg
    rwa [div_lt_iff₀ hs0, zero_mul] at this
  exact hmem

/-! ### 2. First variation orthogonality -/

/-- **First variation orthogonality.** If a future-directed null geodesic `u` on `[0, b]` (`b > 0`)
emanates from `ι y` of a smooth map `ι : N → M` and its endpoint `(u b).proj` does not lie in
`I⁺(range ι)`, then `(u 0).snd` is `g`-orthogonal to `dι_y(T_y N)`. -/
theorem isNormalAt_of_achronal_null_geodesic [T2Space M] [I.Boundaryless]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {S : Spacetime I M} {ι : N → M} (hι : ContMDiff I' I ∞ ι)
    {u : ℝ → TangentBundle I M} {b : ℝ} (hb : 0 < b)
    (hgeo : S.IsGeodesicVelocityCurveOn u (Icc 0 b))
    (hnull : S.IsFutureNull (u 0).proj (u 0).snd)
    {y : N} (h0 : (u 0).proj = ι y)
    (hnot_fut : (u b).proj ∉ S.chronologicalFuture (range ι)) :
    S.IsNormalAt I' ι y (h0 ▸ (u 0).snd) := by
  intro w
  by_contra hne
  -- Choose `w' ∈ {w, -w}` so `S.g (ι y) (h0 ▸ (u 0).snd) (dι_y w') > 0`.
  obtain ⟨w', hw'_pos⟩ : ∃ w' : TangentSpace I' y,
      0 < S.g (ι y) (h0 ▸ (u 0).snd) (mfderiv I' I ι y w') := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨-w, by rw [map_neg, map_neg]; linarith⟩
    · exact ⟨w, hgt⟩
  set q : M := ι y
  obtain ⟨W⟩ := WhiteheadNbhd.exists_whiteheadNbhd S q
  obtain ⟨r_sym, hr_sym, hr_sym_sub, hrev_ball⟩ := W.exists_reverse_ball
  let φ := extChartAt I q
  let e := trivializationAt E (TangentSpace I) q
  have hq_base : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  set v₀ : E := e.continuousLinearMapAt ℝ q (h0 ▸ (u 0).snd)
  -- Pick `t₀ ∈ (0, b]` small enough that `u([0, t₀]) ⊆ W.set`, `φ (u t₀).proj ∈ ball (φ q) r_sym`,
  -- AND `t₀ • v₀ ∈ ball 0 W.δVel`.
  have hp_cont : ContinuousOn (fun t ↦ (u t).proj) (Icc 0 b) :=
    (FiberBundle.continuous_proj E (TangentSpace I)).comp_continuousOn
      (hgeo.continuousOn (uniqueDiffOn_Icc hb))
  have hmem_W : {t : ℝ | (u t).proj ∈ W.set} ∈ 𝓝[Icc 0 b] 0 :=
    (hp_cont 0 ⟨le_rfl, hb.le⟩).eventually (W.isOpen_set.mem_nhds
      (by dsimp only; rw [h0]; exact W.center_mem_set))
  have hopen_sym : IsOpen ((extChartAt I q).source ∩ extChartAt I q ⁻¹' ball (φ q) r_sym) :=
    (continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q) isOpen_ball
  have hmem_sym : {t : ℝ | (u t).proj ∈
    (extChartAt I q).source ∩ extChartAt I q ⁻¹' ball (φ q) r_sym} ∈
      𝓝[Icc 0 b] 0 :=
    (hp_cont 0 ⟨le_rfl, hb.le⟩).eventually (hopen_sym.mem_nhds
      ⟨by change (u 0).proj ∈ (extChartAt I q).source; rw [h0]; exact mem_extChartAt_source q,
       by change φ (u 0).proj ∈ ball (φ q) r_sym; rw [h0]; exact mem_ball_self hr_sym⟩)
  rw [Metric.mem_nhdsWithin_iff] at hmem_W hmem_sym
  obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := hmem_W
  obtain ⟨δ₂, hδ₂, hδ₂sub⟩ := hmem_sym
  set t₀ : ℝ := min (b / 2) (min (δ₁ / 2) (min (δ₂ / 2) (W.δVel / (2 * (‖v₀‖ + 1)))))
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hb)
    (lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂)
      (div_pos W.hδVel (mul_pos two_pos (by linarith [norm_nonneg v₀])))))
  have ht₀_le_b : t₀ ≤ b := (min_le_left _ _).trans (by linarith)
  have ht₀_W : ∀ t ∈ Icc 0 t₀, (u t).proj ∈ W.set := fun t ht ↦
    hδ₁sub ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have hle : t₀ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [ht.2], ⟨ht.1, ht.2.trans ht₀_le_b⟩⟩
  have hy₀_sym : φ (u t₀).proj ∈ ball (φ q) r_sym :=
    (hδ₂sub ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht₀_pos.le]
      have hle : t₀ ≤ δ₂ / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith, ⟨ht₀_pos.le, ht₀_le_b⟩⟩).2
  have ht₀v_ball : t₀ • v₀ ∈ ball (0 : E) W.δVel := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht₀_pos.le]
    have hle : t₀ ≤ W.δVel / (2 * (‖v₀‖ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hden : 0 < 2 * (‖v₀‖ + 1) := mul_pos two_pos (by linarith [norm_nonneg v₀])
    calc t₀ * ‖v₀‖ ≤ (W.δVel / (2 * (‖v₀‖ + 1))) * (‖v₀‖ + 1) :=
          mul_le_mul hle (lt_add_one _).le (norm_nonneg _) (div_pos W.hδVel hden).le
      _ = W.δVel / 2 := by field_simp [hden.ne']
      _ < W.δVel := half_lt_self W.hδVel
  -- Identify `W.log (φ q) y₀ = t₀ • v₀` by geodesic uniqueness on `[0, 1]`.
  set y₀ : E := φ (u t₀).proj
  have hy₀_coord : y₀ ∈ W.coordSet := hr_sym_sub hy₀_sym
  have hz₀ : (φ q, t₀ • v₀) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel :=
    ⟨mem_ball_self W.hrBall, ht₀v_ball⟩
  have hlog_eq : W.log (φ q) y₀ = t₀ • v₀ := by
    have hgeo_sc : S.IsGeodesicVelocityCurveOn
        (fun r ↦ (⟨(u (t₀ * r)).proj, t₀ • (u (t₀ * r)).snd⟩ : TangentBundle I M)) (Icc 0 1) := by
      have h1 := S.isGeodesicVelocityCurveOn_comp_affine hgeo t₀ 0
      have hsub : Icc (0 : ℝ) 1 ⊆ (fun r ↦ t₀ * r + 0) ⁻¹' Icc 0 b := fun r hr ↦ by
        change t₀ * r + 0 ∈ Icc 0 b; exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
      have h2 := h1.mono hsub
      have hEq : (fun r ↦
        (⟨(u (t₀ * r + 0)).proj, t₀ • (u (t₀ * r + 0)).snd⟩ : TangentBundle I M)) =
          fun r ↦ (⟨(u (t₀ * r)).proj, t₀ • (u (t₀ * r)).snd⟩ : TangentBundle I M) := by
        funext r; rw [add_zero]
      rwa [hEq] at h2
    have hgeo_Φ : S.IsGeodesicVelocityCurveOn
        (fun r ↦ (⟨φ.symm (W.Φ r (φ q, t₀ • v₀)).1,
          e.symmL ℝ (φ.symm (W.Φ r (φ q, t₀ • v₀)).1) (W.Φ r (φ q, t₀ • v₀)).2⟩ :
          TangentBundle I M)) (Icc 0 1) := by
      have hsrc : ∀ r ∈ Icc (0 : ℝ) 1, φ.symm (W.Φ r (φ q, t₀ • v₀)).1 ∈ (chartAt H q).source :=
        fun r hr ↦ by
        simpa [φ, extChartAt_source] using φ.map_target
          (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz₀).1
      rw [S.isGeodesicVelocityCurveOn_iff_coord (uniqueDiffOn_Icc zero_lt_one) hsrc]
      have hα_eq : ∀ r ∈ Icc (0 : ℝ) 1,
        φ (φ.symm (W.Φ r (φ q, t₀ • v₀)).1) = (W.Φ r (φ q, t₀ • v₀)).1 :=
        fun r hr ↦ φ.right_inv (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz₀).1
      have hv_eq : ∀ r ∈ Icc (0 : ℝ) 1,
          e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (φ q, t₀ • v₀)).1)
            (e.symmL ℝ (φ.symm (W.Φ r (φ q, t₀ • v₀)).1) (W.Φ r (φ q, t₀ • v₀)).2) =
            (W.Φ r (φ q, t₀ • v₀)).2 := fun r hr ↦ by
        have hbase : φ.symm (W.Φ r (φ q, t₀ • v₀)).1 ∈ e.baseSet := by
          simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc r hr
        rw [Trivialization.symmL_apply e hbase, e.continuousLinearMapAt_apply_of_mem ℝ hbase,
          e.apply_mk_symm hbase]
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · exact (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r
          (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz₀).2).hasDerivWithinAt.congr
          (fun s hs ↦ hα_eq s hs) (hα_eq r hr)).congr_deriv (hv_eq r hr).symm
      · refine (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt r
          (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz₀).2).hasDerivWithinAt.congr
          (fun s hs ↦ hv_eq s hs) (hv_eq r hr)).congr_deriv ?_
        change -S.christoffel q (W.Φ r (φ q, t₀ • v₀)).1 (W.Φ r (φ q, t₀ • v₀)).2 (W.Φ r (φ q,
          t₀ • v₀)).2 =
          -S.christoffel q (φ (φ.symm (W.Φ r (φ q, t₀ • v₀)).1))
            (e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (φ q, t₀ • v₀)).1)
              (e.symmL ℝ (φ.symm (W.Φ r (φ q, t₀ • v₀)).1) (W.Φ r (φ q, t₀ • v₀)).2))
            (e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (φ q, t₀ • v₀)).1)
              (e.symmL ℝ (φ.symm (W.Φ r (φ q, t₀ • v₀)).1) (W.Φ r (φ q, t₀ • v₀)).2))
        rw [hα_eq r hr, hv_eq r hr]
    have hmatch0 : (⟨φ.symm (W.Φ 0 (φ q, t₀ • v₀)).1,
        e.symmL ℝ (φ.symm (W.Φ 0 (φ q, t₀ • v₀)).1) (W.Φ 0 (φ q, t₀ • v₀)).2⟩ : TangentBundle I M) =
        ⟨(u (t₀ * 0)).proj, t₀ • (u (t₀ * 0)).snd⟩ := by
      rw [W.Φ_zero _ hz₀, mul_zero]
      have hq_inv : φ.symm (φ q) = q := extChartAt_to_inv q
      have hsym : e.symmL ℝ q (t₀ • v₀) = t₀ • (h0 ▸ (u 0).snd) := by
        rw [map_smul]; dsimp only [v₀]
        rw [Trivialization.symmL_apply e hq_base, e.continuousLinearMapAt_apply_of_mem ℝ hq_base,
          e.symm_apply_apply_mk hq_base]
      refine TotalSpace.ext (hq_inv.trans h0.symm) ?_
      have haux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (u₁ : TangentSpace I a₁) (u₂ : TangentSpace I a₂),
          u₁ = t₀ • (h.symm ▸ u₂) → HEq u₁ (t₀ • u₂) := by
        rintro a₁ _ rfl u₁ _ rfl; exact HEq.rfl
      have haux2 : ∀ {a₁ a₂ : M} (h : a₁ = a₂),
          e.symmL ℝ a₁ (t₀ • v₀) = h.symm ▸ e.symmL ℝ a₂ (t₀ • v₀) := by rintro a₁ _ rfl; rfl
      have hcast : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (u₁ : TangentSpace I a₁) (u₂ : TangentSpace I a₂),
          (h ▸ u₁) = u₂ → HEq u₁ u₂ := by rintro a₁ _ rfl u₁ _ rfl; exact HEq.rfl
      refine hcast (hq_inv.trans h0.symm) _ _ ?_
      have hstep1 : (hq_inv.trans h0.symm) ▸ e.symmL ℝ (φ.symm (φ q)) (t₀ • v₀) =
          h0.symm ▸ e.symmL ℝ q (t₀ • v₀) := by
        have htr : ∀ {a b c : M} (h1 : a = b) (h2 : b = c) (z : TangentSpace I a),
            (h1.trans h2) ▸ z = h2 ▸ (h1 ▸ z) := by rintro a _ _ rfl rfl z; rfl
        rw [htr hq_inv h0.symm]
        congr 1
        have htr2 : ∀ {a b : M} (h : a = b), h ▸ e.symmL ℝ a (t₀ • v₀) = e.symmL ℝ b (t₀ • v₀) := by
          rintro a _ rfl; rfl
        exact htr2 hq_inv
      rw [hstep1, hsym]
      have htr3 : ∀ {a b : M} (h : a = b) (z : TangentSpace I a),
        h.symm ▸ (t₀ • (h ▸ z)) = t₀ • z := by
        rintro a _ rfl z; rfl
      exact htr3 h0 (u 0).snd
    have hEq1 := congrArg TotalSpace.proj
      (S.isGeodesicVelocityCurveOn_unique isPreconnected_Icc (uniqueDiffOn_Icc zero_lt_one)
        hgeo_Φ hgeo_sc ⟨le_rfl, zero_le_one⟩ hmatch0 ⟨zero_le_one, le_rfl⟩)
    dsimp only at hEq1
    rw [mul_one] at hEq1
    have hΦ1_eq : (W.Φ 1 (φ q, t₀ • v₀)).1 = y₀ := by
      have h1 := congrArg φ hEq1
      rwa [φ.right_inv (W.Φ_ode 1 ⟨by norm_num, by norm_num⟩ _ hz₀).1] at h1
    have h := W.log_exp (φ q) (t₀ • v₀) W.center_mem_coordSet ht₀v_ball (by rwa [hΦ1_eq])
    rwa [hΦ1_eq] at h
  -- Construct a smooth curve `c : ℝ → N` with `c 0 = y` and `mfderiv c 0 1 = w'`.
  let φ' := extChartAt I' y
  let e' := trivializationAt E' (TangentSpace I') y
  set w'_coord : E' := e'.continuousLinearMapAt ℝ y w'
  let c : ℝ → N := fun s ↦ φ'.symm (φ' y + s • w'_coord)
  have hc0 : c 0 = y := by simp [c, φ']
  have hc_md : HasMFDerivAt 𝓘(ℝ, ℝ) I' c 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w') := by
    have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun s : ℝ ↦ φ' y + s • w'_coord) 0
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w'_coord) := by
      rw [hasMFDerivAt_iff_hasFDerivAt]
      have hd : HasDerivAt (fun s : ℝ ↦ φ' y + s • w'_coord) w'_coord (0 : ℝ) :=
        ((hasDerivAt_const (0 : ℝ) (φ' y)).add
          ((hasDerivAt_id (0 : ℝ)).smul_const w'_coord)).congr_deriv
          (by simp)
      exact hd.hasFDerivAt
    have hsym_md : HasMFDerivAt 𝓘(ℝ, E') I' φ'.symm (φ' y) (e'.symmL ℝ y) := by
      have hsrc : y ∈ (chartAt H' y).source := mem_chart_source H' y
      have hbase : y ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
      have h1 : HasMFDerivAt 𝓘(ℝ, E') I' φ'.symm (φ' y)
          (mfderiv 𝓘(ℝ, E') I' φ'.symm (φ' y)) :=
        ((contMDiffOn_extChartAt_symm (I := I') (n := ∞) (x := y)).contMDiffAt
          ((isOpen_extChartAt_target (I := I') y).mem_nhds (mem_extChartAt_target (I :=
            I') y))).mdifferentiableAt
          (by simp) |>.hasMFDerivAt
      have hφ_md : HasMFDerivAt I' 𝓘(ℝ, E') φ' y (e'.continuousLinearMapAt ℝ y) := by
        refine (hasMFDerivAt_extChartAt (I := I') hsrc).congr_mfderiv ?_
        ext z
        rw [mfderiv_chartAt_eq_tangentCoordChange hsrc,
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc]
      have hcomp :=
        (by rwa [extChartAt_to_inv (I := I') y] : HasMFDerivAt I' 𝓘(ℝ, E') φ' (φ'.symm (φ' y))
        (e'.continuousLinearMapAt ℝ y)).comp (φ' y) h1
      have hid : id =ᶠ[𝓝 (φ' y)] (φ' ∘ φ'.symm) :=
        Filter.eventually_of_mem ((isOpen_extChartAt_target (I :=
          I') y).mem_nhds (mem_extChartAt_target (I := I') y))
          fun z hz ↦ (φ'.right_inv hz).symm
      have hEq : (e'.continuousLinearMapAt ℝ y).comp (mfderiv 𝓘(ℝ, E') I' φ'.symm (φ' y)) =
          ContinuousLinearMap.id ℝ E' :=
        (hcomp.congr_of_eventuallyEq hid).mfderiv.symm.trans (hasMFDerivAt_id (I :=
          𝓘(ℝ, E')) (φ' y)).mfderiv
      refine h1.congr_mfderiv ?_
      ext z
      have hsym_id : ∀ v : TangentSpace I' y, e'.symmL ℝ y (e'.continuousLinearMapAt ℝ y v) = v :=
        fun v ↦ by
        rw [Trivialization.symmL_apply e' hbase, e'.continuousLinearMapAt_apply_of_mem ℝ hbase]
        exact e'.symm_apply_apply_mk hbase v
      have hz := congrArg (fun L : E' →L[ℝ] E' ↦ L z) hEq
      have h2 := congrArg (e'.symmL ℝ y) hz
      change e'.symmL ℝ y (e'.continuousLinearMapAt ℝ y (mfderiv 𝓘(ℝ, E') I' φ'.symm (φ' y) z)) =
        e'.symmL ℝ y z at h2
      exact (hsym_id _).symm.trans h2
    have h0_eq : φ' y + (0 : ℝ) • w'_coord = φ' y := by simp
    have hcomp := (h0_eq.symm ▸ hsym_md).comp (0 : ℝ) hline
    refine hcomp.congr_mfderiv ?_
    ext
    have hbase : y ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
    change e'.symmL ℝ y ((1 : ℝ) • w'_coord) = (1 : ℝ) • w'
    rw [one_smul, one_smul]
    dsimp only [w'_coord]
    rw [Trivialization.symmL_apply e' hbase, e'.continuousLinearMapAt_apply_of_mem ℝ hbase]
    exact e'.symm_apply_apply_mk hbase _
  let α : ℝ → E := fun s ↦ φ (ι (c s))
  have hα0 : α 0 = φ q := by simp [α, hc0, q]
  have hα_hd : HasDerivAt α (e.continuousLinearMapAt ℝ q (mfderiv I' I ι y w')) (0 : ℝ) := by
    have hι_md : HasMFDerivAt I' I ι (c 0) (mfderiv I' I ι y) := by
      rw [hc0]; exact (hι y).mdifferentiableAt (by simp) |>.hasMFDerivAt
    have hφ_md : HasMFDerivAt I 𝓘(ℝ, E) φ (ι (c 0)) (e.continuousLinearMapAt ℝ q) := by
      rw [hc0]
      refine (hasMFDerivAt_extChartAt (I := I) (mem_chart_source H q)).congr_mfderiv ?_
      ext z
      rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source H q),
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H q)]
    have hcomp := (hφ_md.comp (c 0) hι_md).comp (0 : ℝ) hc_md
    have hfd : HasFDerivAt α
        (((e.continuousLinearMapAt ℝ q).comp (mfderiv I' I ι y)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w')) (0 : ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.mp hcomp
    exact hfd.hasDerivAt.congr_deriv (by simp)
  have hf_hd : HasDerivAt (fun s ↦ W.quad y₀ (α s))
      (2 * S.metricInCoord q (φ q) (W.Φ 1 (y₀, W.log y₀ (φ q))).2
        (e.continuousLinearMapAt ℝ q (mfderiv I' I ι y w'))) (0 : ℝ) := by
    have hq_d := W.hasFDerivAt_quad hy₀_coord W.center_mem_coordSet
    have h1 := (hα0.symm ▸ hq_d).comp_hasDerivAt (0 : ℝ) hα_hd
    rwa [hα0] at h1
  -- Evaluate the derivative at `s = 0`: `f'(0) = -2 * t₀ * g(u 0.snd, dι_y w') < 0`.
  have hrev0 := W.radialGeoVel_reverse W.center_mem_coordSet hy₀_coord
    (hrev_ball (φ q) (mem_ball_self hr_sym) y₀ hy₀_sym)
  have hvel_rev : (W.Φ 1 (y₀, W.log y₀ (φ q))).2 = -(t₀ • v₀) := by
    have h := congrArg Neg.neg hrev0.1
    rw [neg_neg, hlog_eq] at h; exact h.symm
  have hf'_neg : 2 * S.metricInCoord q (φ q) (W.Φ 1 (y₀, W.log y₀ (φ q))).2
      (e.continuousLinearMapAt ℝ q (mfderiv I' I ι y w')) < 0 := by
    rw [hvel_rev, map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul, S.metricInCoord_apply,
      extChartAt_to_inv q]
    have hsym_v : e.symmL ℝ q v₀ = h0 ▸ (u 0).snd := by
      dsimp only [v₀]
      rw [Trivialization.symmL_apply e hq_base, e.continuousLinearMapAt_apply_of_mem ℝ hq_base]
      exact e.symm_apply_apply_mk hq_base _
    have hsym_w : e.symmL ℝ q (e.continuousLinearMapAt ℝ q (mfderiv I' I ι y w')) =
      mfderiv I' I ι y w' := by
      rw [Trivialization.symmL_apply e hq_base, e.continuousLinearMapAt_apply_of_mem ℝ hq_base]
      exact e.symm_apply_apply_mk hq_base _
    rw [hsym_v, hsym_w]
    nlinarith
  -- Also `W.quad y₀ (α 0) = 0` and `G(φ q)(W.log (φ q) y₀, T_q) < 0`.
  have hf0 : W.quad y₀ (α 0) = 0 := by
    rw [hα0, ← hrev0.2]
    dsimp only [WhiteheadNbhd.quad]
    rw [hlog_eq, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul, S.metricInCoord_apply,
      extChartAt_to_inv q]
    have hsym_v : e.symmL ℝ q v₀ = h0 ▸ (u 0).snd := by
      dsimp only [v₀]
      rw [Trivialization.symmL_apply e hq_base, e.continuousLinearMapAt_apply_of_mem ℝ hq_base]
      exact e.symm_apply_apply_mk hq_base _
    rw [hsym_v]
    have hnull' : S.IsFutureNull q (h0 ▸ (u 0).snd) := by
      have aux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z : TangentSpace I a₁),
          S.IsFutureNull a₁ z → S.IsFutureNull a₂ (h ▸ z) := by rintro a₁ _ rfl z hz; exact hz
      exact aux h0 (u 0).snd hnull
    rw [hnull'.1.2, mul_zero, mul_zero]
  have hT0_neg : S.metricInCoord q (φ q) (W.log (φ q) y₀)
      (e.continuousLinearMapAt ℝ (φ.symm (φ q)) (S.timeOrientation (φ.symm (φ q)))) < 0 := by
    rw [hlog_eq, map_smul, smul_apply, smul_eq_mul, S.metricInCoord_apply, extChartAt_to_inv q]
    have hsym_v : e.symmL ℝ q v₀ = h0 ▸ (u 0).snd := by
      dsimp only [v₀]
      rw [Trivialization.symmL_apply e hq_base, e.continuousLinearMapAt_apply_of_mem ℝ hq_base]
      exact e.symm_apply_apply_mk hq_base _
    have hsym_T : e.symmL ℝ q (e.continuousLinearMapAt ℝ q (S.timeOrientation q)) =
      S.timeOrientation q := by
      rw [Trivialization.symmL_apply e hq_base, e.continuousLinearMapAt_apply_of_mem ℝ hq_base]
      exact e.symm_apply_apply_mk hq_base _
    rw [hsym_v, hsym_T]
    have hnull' : S.IsFutureNull q (h0 ▸ (u 0).snd) := by
      have aux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z : TangentSpace I a₁),
          S.IsFutureNull a₁ z → S.IsFutureNull a₂ (h ▸ z) := by rintro a₁ _ rfl z hz; exact hz
      exact aux h0 (u 0).snd hnull
    exact mul_neg_of_pos_of_neg ht₀_pos hnull'.2
  have hQ_ev : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), W.quad y₀ (α s) < 0 := by
    have hsub : Ioi (0 : ℝ) ⊆ univ \ {0} := fun s hs ↦ ⟨mem_univ s, hs.ne'⟩
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hf_hd.hasDerivWithinAt).mono_left
      (nhdsWithin_mono 0 hsub)
    filter_upwards [htend.eventually (gt_mem_nhds hf'_neg), self_mem_nhdsWithin] with s hs hs0
    rw [slope_def_field, hf0, sub_zero, sub_zero, div_lt_iff₀ hs0, zero_mul] at hs
    exact hs
  have hα_sym_ev : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), α s ∈ ball (φ q) r_sym :=
    (hα_hd.continuousAt.eventually
      (by rw [hα0]; exact isOpen_ball.mem_nhds (mem_ball_self hr_sym))).filter_mono
      nhdsWithin_le_nhds
  have hιc_src_ev : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), ι (c s) ∈ (chartAt H q).source := by
    have hcont : ContinuousAt (fun s ↦ ι (c s)) 0 :=
      ((hι (c 0)).continuousAt).comp hc_md.continuousAt
    have hnb : (chartAt H q).source ∈ 𝓝 (ι (c 0)) := by
      rw [hc0]; exact (chartAt H q).open_source.mem_nhds (mem_chart_source H q)
    exact (hcont.eventually hnb).filter_mono nhdsWithin_le_nhds
  have hT_ev : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), S.metricInCoord q (α s) (W.log (α s) y₀)
      (e.continuousLinearMapAt ℝ (φ.symm (α s)) (S.timeOrientation (φ.symm (α s)))) < 0 := by
    have hlog_c : ContinuousAt (fun s ↦ W.log (α s) y₀) 0 := by
      have h1 : ContinuousAt (fun z ↦ W.log z y₀) (α 0) := by
        rw [hα0]
        exact ((W.log_contDiff.comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun z hz ↦
            ⟨hz, hy₀_coord⟩)).contDiffAt
            (W.isOpen_coordSet.mem_nhds W.center_mem_coordSet)).continuousAt
      exact h1.comp hα_hd.continuousAt
    have hTfn_c : ContinuousAt (fun s ↦
        e.continuousLinearMapAt ℝ (φ.symm (α s)) (S.timeOrientation (φ.symm (α s)))) 0 := by
      have hsec_c : Continuous (fun p : M ↦ (⟨p, S.timeOrientation p⟩ : TangentBundle I M)) :=
        S.timeOrientation_contMDiff.continuous
      have h1 : ContinuousAt (fun z : E ↦ (e ⟨φ.symm z, S.timeOrientation (φ.symm z)⟩).2) (φ q) :=
        (continuous_snd.continuousAt.comp
          ((e.continuousOn.continuousAt (e.open_source.mem_nhds (by
            rw [e.source_eq, extChartAt_to_inv q]; exact hq_base))).comp hsec_c.continuousAt)).comp
          ((continuousOn_extChartAt_symm q).continuousAt
            ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)))
      have h2 : ContinuousAt (fun z : E ↦
        e.continuousLinearMapAt ℝ (φ.symm z) (S.timeOrientation (φ.symm z))) (φ q) :=
        h1.congr
          (Filter.eventually_of_mem
          ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)) fun z hz ↦ by
          have hzb : φ.symm z ∈ e.baseSet := by
            simpa [e, TangentBundle.trivializationAt_baseSet, φ,
              extChartAt_source] using φ.map_target hz
          exact (e.continuousLinearMapAt_apply_of_mem ℝ hzb _).symm)
      exact (hα0.symm ▸ h2).comp hα_hd.continuousAt
    let bas := Module.finBasis ℝ E
    have hcont_all : ContinuousAt (fun s ↦ S.metricInCoord q (α s) (W.log (α s) y₀)
        (e.continuousLinearMapAt ℝ (φ.symm (α s)) (S.timeOrientation (φ.symm (α s))))) 0 := by
      have hexp (z a b' : E) : S.metricInCoord q z a b' =
          ∑ i, ∑ j, (bas.repr a i * bas.repr b' j) * S.metricInCoord q z (bas i) (bas j) := by
        conv_lhs => rw [← bas.sum_repr a, ← bas.sum_repr b']
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hEq : (fun s ↦ S.metricInCoord q (α s) (W.log (α s) y₀)
          (e.continuousLinearMapAt ℝ (φ.symm (α s)) (S.timeOrientation (φ.symm (α s))))) =
          fun s ↦ ∑ i, ∑ j, (bas.repr (W.log (α s) y₀) i *
            bas.repr (e.continuousLinearMapAt ℝ (φ.symm (α s)) (S.timeOrientation (φ.symm (α s))))
              j) *
            S.metricInCoord q (α s) (bas i) (bas j) := funext fun s ↦ hexp _ _ _
      rw [ContinuousAt, hEq, hexp]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      have h1 :=
        ((LinearMap.toContinuousLinearMap (bas.coord i)).continuous.continuousAt).comp hlog_c
      have h2 :=
        ((LinearMap.toContinuousLinearMap (bas.coord j)).continuous.continuousAt).comp hTfn_c
      have h3 : ContinuousAt (fun s ↦ S.metricInCoord q (α s) (bas i) (bas j)) 0 :=
        ((((((S.contDiffOn_metricInCoord q).clm_apply (contDiffOn_const (c := bas i))).clm_apply
          (contDiffOn_const (c := bas j))).continuousOn).continuousAt
          ((isOpen_extChartAt_target q).mem_nhds
            (by rw [hα0]; exact mem_extChartAt_target q)))).comp
          hα_hd.continuousAt
      exact (h1.tendsto.mul h2.tendsto).mul h3.tendsto
    have hgt : {r : ℝ | r < 0} ∈ 𝓝 (S.metricInCoord q (α 0) (W.log (α 0) y₀)
        (e.continuousLinearMapAt ℝ (φ.symm (α 0)) (S.timeOrientation (φ.symm (α 0))))) := by
      rw [hα0]; exact gt_mem_nhds hT0_neg
    exact (hcont_all.eventually hgt).filter_mono nhdsWithin_le_nhds
  have : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨s, hsQ, hsSym, hsSrc, hsT⟩ :=
    (hQ_ev.and (hα_sym_ev.and (hιc_src_ev.and hT_ev))).exists
  -- `W.quad (α s) y₀ = W.quad y₀ (α s) < 0`, so `ι (c s) ≪ (u t₀).proj ≪_null (u b).proj`.
  have hrev_s := W.radialGeoVel_reverse (hr_sym_sub hsSym) hy₀_coord
    (hrev_ball (α s) hsSym y₀ hy₀_sym)
  have htl_s : W.IsCoordFutureTimelike (α s) (W.log (α s) y₀) :=
    ⟨by change W.quad (α s) y₀ < 0; rw [hrev_s.2]; exact hsQ, hsT⟩
  have hprec1 := W.chronologicallyPrecedes_of_log_futureTimelike (hr_sym_sub hsSym) hy₀_coord htl_s
  have hαs_inv : φ.symm (α s) = ι (c s) := φ.left_inv (by simpa [φ, extChartAt_source] using hsSrc)
  have hsrct₀ : (u t₀).proj ∈ φ.source := by
    simpa [φ, extChartAt_source] using (W.mem_set_iff.mp (ht₀_W t₀ ⟨ht₀_pos.le, le_rfl⟩)).1
  have hy₀_inv : φ.symm y₀ = (u t₀).proj := φ.left_inv hsrct₀
  rw [hαs_inv, hy₀_inv] at hprec1
  have hnull_t₀ : S.IsFutureNull (u t₀).proj (u t₀).snd :=
    S.isFutureNull_of_isGeodesicVelocityCurveOn hb hgeo hnull ⟨ht₀_pos.le, ht₀_le_b⟩
  have hprec2 := pushUp_along_futureNullGeodesic ht₀_le_b
    (hgeo.mono (Icc_subset_Icc_left ht₀_pos.le)) hnull_t₀ hprec1
  exact hnot_fut ⟨ι (c s), ⟨c s, rfl⟩, hprec2⟩

/-! ### 3. Derivative of the Whitehead arrival velocity and the focal-point obstruction -/

/-- Inside a Whitehead neighborhood `W` centered at `q`, let `Ψ(y, x) := (W.Φ 1 (y, W.log y x)).2`
be the coordinate arrival velocity at `x` of the radial geodesic from `y` to `x`. Then at
`(x₀, x₀)` (`x₀ = φ q`), the partial derivative `D_x Ψ(x₀, x₀)` equals `id_E`. -/
lemma WhiteheadNbhd.hasFDerivAt_arrivalVel_center [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {q : M} (W : S.WhiteheadNbhd q) :
    HasFDerivAt (fun x : E ↦ (W.Φ 1 (extChartAt I q q, W.log (extChartAt I q q) x)).2)
      (ContinuousLinearMap.id ℝ E) (extChartAt I q q) := by
  set x₀ : E := extChartAt I q q
  have hx₀ : x₀ ∈ W.coordSet := W.center_mem_coordSet
  have hlog0 : W.log x₀ x₀ = 0 := by
    have h0 : (W.Φ 1 (x₀, 0)).1 = x₀ := by
      have hsc := (W.Φ_scale x₀ (W.eucBall_subset hx₀) 0 (mem_ball_self W.hδVel)
        0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
      simpa [W.Φ_zero (x₀, 0) ⟨W.eucBall_subset hx₀, mem_ball_self W.hδVel⟩] using hsc
    have h := W.log_exp x₀ 0 hx₀ (mem_ball_self W.hδVel) (by rwa [h0])
    rwa [h0] at h
  -- First: `D_v (v ↦ (W.Φ 1 (x₀, v)).2) 0 = id_E` via `W.Φ_scale`.
  have hΦ2_fd : HasFDerivAt (fun v : E ↦ (W.Φ 1 (x₀, v)).2) (ContinuousLinearMap.id ℝ E) 0 := by
    have hsm : ContDiffAt ℝ ∞ (fun v : E ↦ (W.Φ 1 (x₀, v)).2) 0 :=
      (contDiff_snd.comp_contDiffOn
        (W.Φ_contDiff.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
          (fun v hv ↦ ⟨⟨by norm_num, by norm_num⟩, W.eucBall_subset hx₀, hv⟩))).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self W.hδVel))
    refine (hsm.differentiableAt (by simp)).hasFDerivAt.congr_fderiv ?_
    ext w
    have hden : 0 < 2 * (‖w‖ + 1) := mul_pos two_pos (by linarith [norm_nonneg w])
    set c : ℝ := W.δVel / (2 * (‖w‖ + 1))
    have hcpos : 0 < c := div_pos W.hδVel hden
    have hcw : c • w ∈ ball (0 : E) W.δVel := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hcpos.le]
      calc c * ‖w‖ ≤ c * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (lt_add_one _).le hcpos.le
        _ = W.δVel / 2 := by dsimp [c]; field_simp [hden.ne']
        _ < W.δVel := half_lt_self W.hδVel
    have hd1 : HasDerivAt (fun s : ℝ ↦ (W.Φ 1 (x₀, s • (c • w))).2)
        (fderiv ℝ (fun v : E ↦ (W.Φ 1 (x₀, v)).2) 0 (c • w)) (0 : ℝ) := by
      have hs : HasDerivAt (fun s : ℝ ↦ s • (c • w)) (c • w) (0 : ℝ) :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (c • w)).congr_deriv (one_smul ℝ _)
      have h0 : (0 : ℝ) • (c • w) = 0 := zero_smul ℝ _
      have h := (h0.symm ▸ (hsm.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hs
      rwa [h0] at h
    have hd2 : HasDerivWithinAt (fun s : ℝ ↦ (W.Φ 1 (x₀, s • (c • w))).2) (c • w) (Icc 0 1) 0 := by
      have hode := W.Φ_ode 0 ⟨by norm_num, by norm_num⟩ (x₀, c • w) ⟨W.eucBall_subset hx₀, hcw⟩
      have hcont : ContinuousAt (fun s : ℝ ↦ (W.Φ s (x₀, c • w)).2) 0 :=
        ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hode.2).continuousAt
      -- Differentiate `s ↦ s • (W.Φ s (x₀, c • w)).2` at `s = 0`.
      have hmul : HasDerivAt (fun s : ℝ ↦ s • (W.Φ s (x₀, c • w)).2) (c • w) (0 : ℝ) := by
        have h := (hasDerivAt_id (0 : ℝ)).smul
          ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hode.2)
        have h0v : (W.Φ 0 (x₀, c • w)).2 = c • w :=
          congrArg Prod.snd (W.Φ_zero (x₀, c • w) ⟨W.eucBall_subset hx₀, hcw⟩)
        exact h.congr_deriv (by simp [h0v])
      refine hmul.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · exact (W.Φ_scale x₀ (W.eucBall_subset hx₀) (c • w) hcw s hs 1 ⟨zero_le_one, le_rfl⟩).2.trans
          (by rw [mul_one])
      · exact (W.Φ_scale x₀ (W.eucBall_subset hx₀) (c • w) hcw 0 ⟨le_rfl, zero_le_one⟩ 1
          ⟨zero_le_one, le_rfl⟩).2.trans (by rw [mul_one])
    have heqc : fderiv ℝ (fun v : E ↦ (W.Φ 1 (x₀, v)).2) 0 (c • w) = c • w :=
      (hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl,
        zero_le_one⟩)).symm.trans
        (hd2.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩))
    rw [map_smul] at heqc
    exact smul_right_injective E hcpos.ne' heqc
  -- Second: `D_x (W.log x₀) x₀ = id_E` (same 10-line chain rule from `chartExp x₀ (log x₀ x) = x`).
  have hlog_fd : HasFDerivAt (W.log x₀) (ContinuousLinearMap.id ℝ E) x₀ := by
    have hce_fd : HasFDerivAt (W.chartExp x₀) (ContinuousLinearMap.id ℝ E) 0 := by
      have hce_sm : ContDiffAt ℝ ∞ (W.chartExp x₀) 0 :=
        (contDiff_fst.comp_contDiffOn
          (W.Φ_contDiff.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
            (fun u hu ↦ ⟨⟨by norm_num, by norm_num⟩, W.eucBall_subset hx₀, hu⟩))).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_self W.hδVel))
      refine (hce_sm.differentiableAt (by simp)).hasFDerivAt.congr_fderiv ?_
      ext w
      have hden : 0 < 2 * (‖w‖ + 1) := mul_pos two_pos (by linarith [norm_nonneg w])
      set c : ℝ := W.δVel / (2 * (‖w‖ + 1))
      have hcpos : 0 < c := div_pos W.hδVel hden
      have hcw : c • w ∈ ball (0 : E) W.δVel := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hcpos.le]
        calc c * ‖w‖ ≤ c * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (lt_add_one _).le hcpos.le
          _ = W.δVel / 2 := by dsimp [c]; field_simp [hden.ne']
          _ < W.δVel := half_lt_self W.hδVel
      have hd1 : HasDerivAt (fun s : ℝ ↦ W.chartExp x₀ (s • (c • w)))
          (fderiv ℝ (W.chartExp x₀) 0 (c • w)) (0 : ℝ) := by
        have hs : HasDerivAt (fun s : ℝ ↦ s • (c • w)) (c • w) (0 : ℝ) :=
          ((hasDerivAt_id (0 : ℝ)).smul_const (c • w)).congr_deriv (one_smul ℝ _)
        have h0 : (0 : ℝ) • (c • w) = 0 := zero_smul ℝ _
        have h :=
          (h0.symm ▸ (hce_sm.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hs
        rwa [h0] at h
      have hd2 : HasDerivWithinAt (fun s : ℝ ↦ W.chartExp x₀ (s • (c • w))) (c • w) (Icc 0 1) 0 :=
        by
        have hode := W.Φ_ode 0 ⟨by norm_num, by norm_num⟩ (x₀, c • w) ⟨W.eucBall_subset hx₀, hcw⟩
        have h0v : (W.Φ 0 (x₀, c • w)).2 = c • w :=
          congrArg Prod.snd (W.Φ_zero (x₀, c • w) ⟨W.eucBall_subset hx₀, hcw⟩)
        have h := (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          hode.2).hasDerivWithinAt (s := Icc 0 1)).congr_deriv h0v
        refine h.congr (fun s hs ↦ ?_) ?_
        · simpa [WhiteheadNbhd.chartExp] using
            (W.Φ_scale x₀ (W.eucBall_subset hx₀) (c • w) hcw s hs 1 ⟨zero_le_one, le_rfl⟩).1
        · simpa [WhiteheadNbhd.chartExp] using
            (W.Φ_scale x₀ (W.eucBall_subset hx₀) (c • w) hcw 0 ⟨le_rfl, zero_le_one⟩ 1
              ⟨zero_le_one, le_rfl⟩).1
      have heqc : fderiv ℝ (W.chartExp x₀) 0 (c • w) = c • w :=
        (hd1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl,
          zero_le_one⟩)).symm.trans
          (hd2.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩))
      rw [map_smul] at heqc
      exact smul_right_injective E hcpos.ne' heqc
    have hlog_sm : ContDiffAt ℝ ∞ (W.log x₀) x₀ :=
      (W.log_contDiff.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun z hz ↦ ⟨hx₀, hz⟩)).contDiffAt (W.isOpen_coordSet.mem_nhds hx₀)
    have hlog_d := hlog_sm.differentiableAt (by simp)
    have hcomp_id : id =ᶠ[𝓝 x₀] fun z ↦ W.chartExp x₀ (W.log x₀ z) :=
      Filter.eventually_of_mem (W.isOpen_coordSet.mem_nhds hx₀) fun z hz ↦
        (W.exp_log x₀ z hx₀ hz).symm
    have hce_d0' : HasFDerivAt (W.chartExp x₀) (ContinuousLinearMap.id ℝ E) (W.log x₀ x₀) := by
      rw [hlog0]; exact hce_fd
    have hcomp := (hce_d0'.comp x₀ hlog_d.hasFDerivAt).congr_of_eventuallyEq hcomp_id
    have heq := hcomp.unique (hasFDerivAt_id x₀)
    rw [ContinuousLinearMap.id_comp] at heq
    rw [← heq]; exact hlog_d.hasFDerivAt
  have hΦ2' : HasFDerivAt (fun v : E ↦
    (W.Φ 1 (x₀, v)).2) (ContinuousLinearMap.id ℝ E) (W.log x₀ x₀) := by
    rw [hlog0]; exact hΦ2_fd
  change HasFDerivAt ((fun v : E ↦ (W.Φ 1 (x₀, v)).2) ∘ W.log x₀) (ContinuousLinearMap.id ℝ E) x₀
  exact (hΦ2'.comp x₀ hlog_fd).congr_fderiv (ContinuousLinearMap.id_comp _)

/-- **Focal point breaks achronality.**
Let `ι : N → M` be smooth, `u` a future null geodesic on `[0, b]` (`b > 0`), and `t₁ ∈ (0, b)`.
Suppose `s ↦ v₀ s` is a smooth 1-parameter family of `ι`-normal future null vectors along a smooth
curve `c : ℝ → N` (`(v₀ s).proj = ι (c s)`, `v₀ 0 = u 0`) defined on `Ioo (-ε) ε` with
`Icc 0 b ⊆ S.geoDomain (v₀ s)`. Let `γ (s, t) := (S.maxGeo (v₀ s) t).proj` and in the chart
`φ := extChartAt I (u t₁).proj` let `α(s, t) := φ (γ(s, t))`. If the variation field vanishes at
`(0, t₁)` (`deriv (fun s ↦ α (s, t₁)) 0 = 0`) while its velocity derivative
`deriv (fun t ↦ deriv (fun s ↦ α (s, t)) 0) t₁` is not a scalar multiple of the coordinate velocity
`triv (u t₁).snd`, then `(u b).proj ∈ S.chronologicalFuture (range ι)`. -/
theorem mem_chronologicalFuture_of_focal_point [T2Space M] [I.Boundaryless]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {S : Spacetime I M} {ι : N → M} (hι : ContMDiff I' I ∞ ι)
    {u : ℝ → TangentBundle I M} {b t₁ ε : ℝ} (ht₁0 : 0 < t₁) (ht₁b : t₁ < b) (hε : 0 < ε)
    (hgeo : S.IsGeodesicVelocityCurveOn u (Icc 0 b))
    {c : ℝ → N} {v₀ : ℝ → TangentBundle I M}
    (hc_sm : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ c (Ioo (-ε) ε))
    (hv₀_sm : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ v₀ (Ioo (-ε) ε))
    (hv₀_0 : v₀ 0 = u 0)
    (hv₀_proj : ∀ s ∈ Ioo (-ε) ε, (v₀ s).proj = ι (c s))
    (hv₀_null : ∀ s ∈ Ioo (-ε) ε, S.IsFutureNull (v₀ s).proj (v₀ s).snd)
    (hv₀_norm : ∀ (s : ℝ) (hs : s ∈ Ioo (-ε) ε),
      S.IsNormalAt I' ι (c s) (hv₀_proj s hs ▸ (v₀ s).snd))
    (hv₀_dom : ∀ s ∈ Ioo (-ε) ε, Icc 0 b ⊆ S.geoDomain (v₀ s))
    (hJ_zero : deriv (fun s ↦ extChartAt I (u t₁).proj (S.maxGeo (v₀ s) t₁).proj) 0 = 0)
    (hDJ_not_prop : ∀ k : ℝ,
      deriv (fun t ↦ deriv (fun s ↦ extChartAt I (u t₁).proj (S.maxGeo (v₀ s) t).proj) 0) t₁ ≠
        k • (trivializationAt E (TangentSpace I) (u t₁).proj).continuousLinearMapAt ℝ
          (u t₁).proj (u t₁).snd) :
    (u b).proj ∈ S.chronologicalFuture (range ι) := by
  have hb : 0 < b := ht₁0.trans ht₁b
  -- Step 1: Global smoothness of `γ(s, t) := (S.maxGeo (v₀ s) t).proj` on an open rectangle
  -- `Ioo (-ε₁) ε₁ ×ˢ Ioo (-δ_dom) (b + δ_dom)` (using `isOpen_geoFlowDomain` + tube lemma).
  let γ : ℝ × ℝ → M := fun p ↦ (S.maxGeo (v₀ p.1) p.2).proj
  have hmax_eq_u : ∀ t ∈ Icc (0 : ℝ) b, S.maxGeo (v₀ 0) t = u t := by
    have hgeo0 : S.IsGeodesicVelocityCurveOn (S.maxGeo (v₀ 0)) (Icc 0 b) :=
      (S.isGeodesicVelocityCurveOn_maxGeo (v₀ 0)).mono (hv₀_dom 0 ⟨by linarith, hε⟩)
    intro t ht
    exact S.isGeodesicVelocityCurveOn_unique isPreconnected_Icc (uniqueDiffOn_Icc hb)
      hgeo0 hgeo ⟨le_rfl, hb.le⟩ (by rw [S.maxGeo_zero, hv₀_0]) ht
  have hopen_flow : IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ (p.2, v₀ p.1) ∈ S.geoFlowDomain} := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, v₀ p.1)) (Ioo (-ε) ε ×ˢ univ) :=
      continuousOn_snd.prodMk (hv₀_sm.continuousOn.comp continuousOn_fst (fun _ hp ↦ hp.1))
    have h1 := hcont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) S.isOpen_geoFlowDomain
    convert h1 using 1; ext ⟨s, t⟩; simp
  have htube : ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) b) ⊆
      {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧ (p.2, v₀ p.1) ∈ S.geoFlowDomain} := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs0 : s = 0 := mem_singleton_iff.mp hs
    subst hs0
    exact ⟨⟨by linarith, hε⟩, hv₀_dom 0 ⟨by linarith, hε⟩ ht⟩
  obtain ⟨Us, Ut, hUs_open, hUt_open, h0_Us, hIcc_Ut, hprod_sub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_Icc (a := (0 : ℝ)) (b := b)) hopen_flow htube
  obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.mem_nhds_iff.mp (hUs_open.mem_nhds (h0_Us (mem_singleton _)))
  have hε₁' : 0 < min ε ε₁ := lt_min hε hε₁
  set ε₀ : ℝ := min ε ε₁
  have hε₀_sub : ∀ s ∈ Ioo (-ε₀) ε₀, s ∈ Us ∧ s ∈ Ioo (-ε) ε := fun s hs ↦ by
    have h1 : s ∈ ball (0 : ℝ) ε₁ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1, min_le_right ε ε₁], by linarith [hs.2, min_le_right ε ε₁]⟩
    exact ⟨hε₁_sub h1, by linarith [hs.1, min_le_left ε ε₁], by linarith [hs.2, min_le_left ε ε₁]⟩
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ γ (Ioo (-ε₀) ε₀ ×ˢ Ut) := by
    have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.fst (Ioo (-ε₀) ε₀ ×ˢ Ut) := by
      rw [contMDiffOn_iff_contDiffOn]; exact contDiffOn_fst
    have hsnd : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd (Ioo (-ε₀) ε₀ ×ˢ Ut) := by
      rw [contMDiffOn_iff_contDiffOn]; exact contDiffOn_snd
    have hpair : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E))) ∞
        (fun p : ℝ × ℝ ↦ (p.2, v₀ p.1)) (Ioo (-ε₀) ε₀ ×ˢ Ut) :=
      hsnd.prodMk (hv₀_sm.comp hfst (fun p hp ↦ (hε₀_sub p.1 hp.1).2))
    exact S.contMDiffOn_maxGeo_proj.comp hpair fun p hp ↦
      (hprod_sub ⟨(hε₀_sub p.1 hp.1).1, hp.2⟩).2
  -- Step 2: Global conservation law `H(s, t) := g(∂_s γ(s, t), ∂_t γ(s, t)) = 0` for all `s ∈ (-ε₀,
  -- ε₀)`, `t ∈ [0, b]`.
  let Hfun : ℝ → ℝ → ℝ := fun s t ↦
    S.g (γ (s, t)) (mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ (s', t)) s (1 : ℝ)) (S.maxGeo (v₀ s) t).snd
  have hH_zero : ∀ s ∈ Ioo (-ε₀) ε₀, ∀ t ∈ Icc (0 : ℝ) b, Hfun s t = 0 := by
    intro s hs
    have hs_in : s ∈ Ioo (-ε) ε := (hε₀_sub s hs).2
    -- First: `Hfun s 0 = 0` by `hv₀_norm s`.
    have hH0 : Hfun s 0 = 0 := by
      have hEq : (fun s' ↦ γ (s', 0)) =ᶠ[𝓝 s] (ι ∘ c) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs_in) fun s' hs' ↦ by
          dsimp only [γ, Function.comp_def]; rw [S.maxGeo_zero, hv₀_proj s' hs']
      have hmd_c : MDifferentiableAt 𝓘(ℝ, ℝ) I' c s :=
        (hc_sm.contMDiffAt (isOpen_Ioo.mem_nhds hs_in)).mdifferentiableAt (by simp)
      have hmd_ι : MDifferentiableAt I' I ι (c s) := (hι (c s)).mdifferentiableAt (by simp)
      have hmf_eq : mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ (s', 0)) s =
          (mfderiv I' I ι (c s)).comp (mfderiv 𝓘(ℝ, ℝ) I' c s) := by
        have h1 := hEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)
        rw [h1]
        exact (hmd_ι.hasMFDerivAt.comp s hmd_c.hasMFDerivAt).mfderiv
      have h0_eq : S.maxGeo (v₀ s) 0 = v₀ s := S.maxGeo_zero (v₀ s)
      have hp_eq : γ (s, 0) = ι (c s) := by dsimp [γ]; rw [h0_eq, hv₀_proj s hs_in]
      dsimp only [Hfun]
      rw [hmf_eq]
      have hnorm_s := hv₀_norm s hs_in (mfderiv 𝓘(ℝ, ℝ) I' c s (1 : ℝ))
      have haux : ∀ {p₁ p₂ : TangentBundle I M} (hp : p₁ = p₂) (hpr : p₂.proj = ι (c s))
          (w : TangentSpace I (ι (c s))) (w₁ : TangentSpace I p₁.proj),
          HEq w₁ w → S.g (ι (c s)) (hpr ▸ p₂.snd) w = 0 → S.g p₁.proj w₁ p₁.snd = 0 := by
        rintro _ ⟨a, v⟩ rfl hpr w w₁ hw h0g
        dsimp at hpr; subst hpr; cases hw; rw [S.symm]; exact h0g
      refine haux h0_eq (hv₀_proj s hs_in) (mfderiv I' I ι (c s) (mfderiv 𝓘(ℝ,
        ℝ) I' c s (1 : ℝ))) _ ?_ hnorm_s
      exact HEq.rfl
    have hH_deriv : ∀ t₀ ∈ Icc (0 : ℝ) b, HasDerivAt (Hfun s) 0 t₀ := by
      intro t₀ ht₀
      set q₀ : M := γ (s, t₀)
      let φ₀ := extChartAt I q₀
      let e₀ := trivializationAt E (TangentSpace I) q₀
      have hopen_loc : IsOpen ((Ioo (-ε₀) ε₀ ×ˢ Ut) ∩ γ ⁻¹' (chartAt H q₀).source) :=
        hγ_sm.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod hUt_open)
          (chartAt H q₀).open_source
      have hmem_loc : (s, t₀) ∈ (Ioo (-ε₀) ε₀ ×ˢ Ut) ∩ γ ⁻¹' (chartAt H q₀).source :=
        ⟨⟨hs, hIcc_Ut ht₀⟩, mem_chart_source H q₀⟩
      rw [Metric.isOpen_iff] at hopen_loc
      obtain ⟨r₀, hr₀, hr₀_sub⟩ := hopen_loc (s, t₀) hmem_loc
      set α₀ : ℝ × ℝ → E := fun p ↦ φ₀ (γ p)
      have hα₀_sm : ContDiffAt ℝ ∞ α₀ (s, t₀) := by
        have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ α₀ (ball (s, t₀) r₀) :=
          (contMDiffOn_extChartAt (I := I) (x := q₀)).comp
            (hγ_sm.mono (fun p hp ↦ (hr₀_sub hp).1))
            (fun p hp ↦ by simpa [φ₀, extChartAt_source] using (hr₀_sub hp).2)
        rw [contMDiffOn_iff_contDiffOn] at h1
        exact h1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))
      let α₀s : ℝ × ℝ → E := fun p ↦ deriv (fun s' ↦ α₀ (s', p.2)) p.1
      let α₀t : ℝ × ℝ → E := fun p ↦ deriv (fun t' ↦ α₀ (p.1, t')) p.2
      have hball_eq : ∀ p ∈ ball (s, t₀) r₀,
          α₀s p = e₀.continuousLinearMapAt ℝ (γ p) (mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦
            γ (s', p.2)) p.1 (1 : ℝ)) ∧
          α₀t p = e₀.continuousLinearMapAt ℝ (γ p) (S.maxGeo (v₀ p.1) p.2).snd ∧
          Hfun p.1 p.2 = S.metricInCoord q₀ (α₀ p) (α₀s p) (α₀t p) ∧
          S.metricInCoord q₀ (α₀ p) (α₀t p) (α₀t p) = 0 ∧
          HasDerivAt (fun t' ↦ α₀t (p.1, t')) (-S.christoffel q₀ (α₀ p) (α₀t p) (α₀t p)) p.2 := by
        intro p hp
        have hsrc : γ p ∈ (chartAt H q₀).source := (hr₀_sub hp).2
        have hbase : γ p ∈ e₀.baseSet := by
          simpa [e₀, TangentBundle.trivializationAt_baseSet] using hsrc
        have hφ_md : HasMFDerivAt I 𝓘(ℝ, E) φ₀ (γ p) (e₀.continuousLinearMapAt ℝ (γ p)) := by
          refine (hasMFDerivAt_extChartAt (I := I) hsrc).congr_mfderiv ?_
          ext z
          rw [mfderiv_chartAt_eq_tangentCoordChange hsrc,
            TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc]
        have hγ_s_md : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s' ↦ γ (s', p.2)) p.1 := by
          have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s' ↦ (s', p.2)) p.1 := by
            rw [contMDiffAt_iff_contDiffAt]; exact contDiffAt_id.prodMk contDiffAt_const
          exact ((hγ_sm.contMDiffAt ((isOpen_Ioo.prod hUt_open).mem_nhds (hr₀_sub hp).1)).comp p.1
            h1).mdifferentiableAt
            (by simp)
        have hαs_eq : α₀s p = e₀.continuousLinearMapAt ℝ (γ p)
            (mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ (s', p.2)) p.1 (1 : ℝ)) := by
          have hcomp := hφ_md.comp p.1 hγ_s_md.hasMFDerivAt
          have hfd : HasFDerivAt (fun s' ↦ α₀ (s', p.2))
              ((e₀.continuousLinearMapAt ℝ (γ p)).comp (mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦
                γ (s', p.2)) p.1)) p.1 :=
            hasMFDerivAt_iff_hasFDerivAt.mp hcomp
          exact hfd.hasDerivAt.deriv
        obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp isOpen_ball p hp
        have hmem_t : ∀ t' ∈ ball p.2 ρ, (p.1, t') ∈ ball (s, t₀) r₀ := fun t' ht' ↦
          hρsub (by rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hρ,
            by simpa [mem_ball] using ht'⟩)
        have hsrc_t : ∀ t' ∈ ball p.2 ρ, (S.maxGeo (v₀ p.1) t').proj ∈ (chartAt H q₀).source :=
          fun t' ht' ↦
          (hr₀_sub (hmem_t t' ht')).2
        have hdom_t : ball p.2 ρ ⊆ S.geoDomain (v₀ p.1) := fun t' ht' ↦ by
          have h1 := (hr₀_sub (hmem_t t' ht')).1
          have hpt : (p.1, t') ∈ Us ×ˢ Ut := ⟨(hε₀_sub p.1 h1.1).1, h1.2⟩
          exact (hprod_sub hpt).2
        have hgeo_t := (S.isGeodesicVelocityCurveOn_maxGeo (v₀ p.1)).mono hdom_t
        obtain ⟨hα_geo, hv_geo⟩ :=
          (S.isGeodesicVelocityCurveOn_iff_coord isOpen_ball.uniqueDiffOn hsrc_t).mp hgeo_t
        have hαt_hd : HasDerivAt (fun t' ↦ α₀ (p.1, t'))
            (e₀.continuousLinearMapAt ℝ (γ p) (S.maxGeo (v₀ p.1) p.2).snd) p.2 :=
          (hα_geo p.2 (mem_ball_self hρ)).hasDerivAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
        have hαt_eq : α₀t p = e₀.continuousLinearMapAt ℝ (γ p) (S.maxGeo (v₀ p.1) p.2).snd :=
          hαt_hd.deriv
        have hαt_ev : (fun t' ↦ α₀t (p.1, t')) =ᶠ[𝓝 p.2]
            fun t' ↦
              e₀.continuousLinearMapAt ℝ (S.maxGeo (v₀ p.1) t').proj (S.maxGeo (v₀ p.1) t').snd :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) fun t' ht' ↦
            ((hα_geo t' ht').hasDerivAt (isOpen_ball.mem_nhds ht')).deriv
        have hαt_ode : HasDerivAt (fun t' ↦ α₀t (p.1, t'))
            (-S.christoffel q₀ (α₀ p) (α₀t p) (α₀t p)) p.2 := by
          have h1 :=
            (hv_geo p.2 (mem_ball_self hρ)).hasDerivAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
          have h2 : HasDerivAt (fun t' ↦ α₀t (p.1, t'))
              (-S.christoffel q₀ (α₀ p)
                (e₀.continuousLinearMapAt ℝ (γ p) (S.maxGeo (v₀ p.1) p.2).snd)
                (e₀.continuousLinearMapAt ℝ (γ p) (S.maxGeo (v₀ p.1) p.2).snd)) p.2 :=
            h1.congr_of_eventuallyEq hαt_ev
          rwa [← hαt_eq] at h2
        have hφ_inv : φ₀.symm (α₀ p) = γ p :=
          φ₀.left_inv (by simpa [φ₀, extChartAt_source] using hsrc)
        have hsym_s : e₀.symmL ℝ (φ₀.symm (α₀ p)) (α₀s p) =
            mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦ γ (s', p.2)) p.1 (1 : ℝ) := by
          rw [hφ_inv, hαs_eq, Trivialization.symmL_apply e₀ hbase,
            e₀.continuousLinearMapAt_apply_of_mem ℝ hbase, e₀.symm_apply_apply_mk hbase]
        have hsym_t : e₀.symmL ℝ (φ₀.symm (α₀ p)) (α₀t p) = (S.maxGeo (v₀ p.1) p.2).snd := by
          rw [hφ_inv, hαt_eq, Trivialization.symmL_apply e₀ hbase,
            e₀.continuousLinearMapAt_apply_of_mem ℝ hbase, e₀.symm_apply_apply_mk hbase]
        have hH_eq : Hfun p.1 p.2 = S.metricInCoord q₀ (α₀ p) (α₀s p) (α₀t p) := by
          rw [S.metricInCoord_apply, hsym_s, hsym_t, hφ_inv]
        have hnull_p : S.metricInCoord q₀ (α₀ p) (α₀t p) (α₀t p) = 0 := by
          rw [S.metricInCoord_apply, hsym_t, hφ_inv]
          have hp1_in : p.1 ∈ Ioo (-ε) ε := (hε₀_sub p.1 (hr₀_sub hp).1.1).2
          have hp2_dom : p.2 ∈ S.geoDomain (v₀ p.1) :=
            (hprod_sub ⟨(hε₀_sub p.1 (hr₀_sub hp).1.1).1, (hr₀_sub hp).1.2⟩).2
          exact (g_maxGeo_const (S := S) (v₀ p.1) hp2_dom).trans (hv₀_null p.1 hp1_in).1.2
        exact ⟨hαs_eq, hαt_eq, hH_eq, hnull_p, hαt_ode⟩
      obtain ⟨hα_s, hα_t, hαs_t, hαt_s, _⟩ := contDiffAt_prod_partials hα₀_sm
      have hαt_t : HasDerivAt (fun t' ↦
        α₀t (s, t')) (-S.christoffel q₀ (α₀ (s, t₀)) (α₀t (s, t₀)) (α₀t (s, t₀))) t₀ :=
        (hball_eq (s, t₀) (mem_ball_self hr₀)).2.2.2.2
      have hmem_tgt : α₀ (s, t₀) ∈ φ₀.target := by
        dsimp [α₀]; rw [show γ (s, t₀) = q₀ from rfl]; exact mem_extChartAt_target q₀
      have hH_d1 := hasDerivAt_metricInCoord (S := S) (q := q₀) hmem_tgt rfl hα_t hαs_t hαt_t
      have hnull_ds := hasDerivAt_metricInCoord (S := S) (q := q₀) hmem_tgt rfl hα_s hαt_s hαt_s
      have hnull_ev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 s] fun s' ↦
        S.metricInCoord q₀ (α₀ (s', t₀)) (α₀t (s', t₀)) (α₀t (s', t₀)) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with s' hs'
        have hp : (s', t₀) ∈ ball (s, t₀) r₀ := by
          rw [mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [mem_ball] using hs', by simpa using hr₀⟩
        exact (hball_eq (s', t₀) hp).2.2.2.1.symm
      have h0_eq := (hnull_ds.congr_of_eventuallyEq hnull_ev).unique (hasDerivAt_const s (0 : ℝ))
      have hH_ev : Hfun s =ᶠ[𝓝 t₀] fun t' ↦
        S.metricInCoord q₀ (α₀ (s, t')) (α₀s (s, t')) (α₀t (s, t')) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with t' ht'
        have hp : (s, t') ∈ ball (s, t₀) r₀ := by
          rw [mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa using hr₀, by simpa [mem_ball] using ht'⟩
        exact (hball_eq (s, t') hp).2.2.1
      refine (hH_d1.congr_of_eventuallyEq hH_ev).congr_deriv ?_
      rw [neg_add_cancel, map_zero, add_zero, S.christoffel_symm (α₀t (s, t₀)) (α₀s (s, t₀))]
      rw [S.metricInCoord_symm q₀ (α₀ (s, t₀)) (α₀t (s, t₀))
        (fderiv ℝ (fderiv ℝ α₀) (s, t₀) (0, 1) (1,
          0) + S.christoffel q₀ (α₀ (s, t₀)) (α₀s (s, t₀)) (α₀t (s, t₀)))] at h0_eq
      linarith
    intro t ht
    have hconst := (convex_Icc (0 : ℝ) b).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hH_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hH_deriv r hr).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc hb r hr)]
        ext; simp)
      ⟨le_rfl, hb.le⟩ ht
    exact hconst.symm.trans hH0
  -- Step 3: Work inside ONE Whitehead neighborhood `W` around `q := (u t₁).proj`.
  set q : M := (u t₁).proj
  obtain ⟨W⟩ := WhiteheadNbhd.exists_whiteheadNbhd S q
  obtain ⟨r_sym, hr_sym, hr_sym_sub, hrev_ball⟩ := W.exists_reverse_ball
  let φ := extChartAt I q
  let e := trivializationAt E (TangentSpace I) q
  set x₀ : E := φ q
  have hx₀ : x₀ ∈ W.coordSet := W.center_mem_coordSet
  -- Shrink to a product neighborhood `ball 0 r_s ×ˢ ball t₁ r_t ⊆ Ioo (-ε₀) ε₀ ×ˢ Ut` mapped into
  -- `ball x₀ r_sym`.
  have hopen_sym : IsOpen ((Ioo (-ε₀) ε₀ ×ˢ Ut) ∩
    γ ⁻¹' ((chartAt H q).source ∩ φ ⁻¹' ball x₀ r_sym)) := by
    have h1 : IsOpen ((chartAt H q).source ∩ φ ⁻¹' ball x₀ r_sym) := by
      have h := (continuousOn_extChartAt (I := I) q).isOpen_inter_preimage
        (isOpen_extChartAt_source (I := I) q) (isOpen_ball (x := x₀) (ε := r_sym))
      simpa [φ, extChartAt_source] using h
    exact hγ_sm.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod hUt_open) h1
  have h0t1_mem : (0,
    t₁) ∈ (Ioo (-ε₀) ε₀ ×ˢ Ut) ∩ γ ⁻¹' ((chartAt H q).source ∩ φ ⁻¹' ball x₀ r_sym) := by
    have hγ0t1 : γ (0, t₁) = q := by dsimp [γ, q]; rw [hmax_eq_u t₁ ⟨ht₁0.le, ht₁b.le⟩]
    refine ⟨⟨⟨by linarith, hε₁'⟩, hIcc_Ut ⟨ht₁0.le, ht₁b.le⟩⟩, ?_⟩
    change γ (0, t₁) ∈ (chartAt H q).source ∧ φ (γ (0, t₁)) ∈ ball x₀ r_sym
    rw [hγ0t1]; exact ⟨mem_chart_source H q, mem_ball_self hr_sym⟩
  rw [Metric.isOpen_iff] at hopen_sym
  obtain ⟨r_loc, hr_loc, hr_loc_sub⟩ := hopen_sym (0, t₁) h0t1_mem
  let α : ℝ × ℝ → E := fun p ↦ φ (γ p)
  have hα_sm : ContDiffOn ℝ ∞ α (ball ((0 : ℝ), t₁) r_loc) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ α (ball ((0 : ℝ), t₁) r_loc) :=
      (contMDiffOn_extChartAt (I := I) (x := q)).comp
        (hγ_sm.mono (fun p hp ↦ (hr_loc_sub hp).1))
        (fun p hp ↦ by simpa [φ, extChartAt_source] using (hr_loc_sub hp).2.1)
    rwa [contMDiffOn_iff_contDiffOn] at h1
  let αs : ℝ × ℝ → E := fun p ↦ deriv (fun s' ↦ α (s', p.2)) p.1
  let αt : ℝ × ℝ → E := fun p ↦ deriv (fun t' ↦ α (p.1, t')) p.2
  set T₀ : E := e.continuousLinearMapAt ℝ q (u t₁).snd
  set J' : E := deriv (fun t ↦ αs (0, t)) t₁
  have hJ0 : αs (0, t₁) = 0 := hJ_zero
  have hα_ball_props : ∀ p ∈ ball ((0 : ℝ), t₁) r_loc,
      α p ∈ ball x₀ r_sym ∧
      αt p = e.continuousLinearMapAt ℝ (γ p) (S.maxGeo (v₀ p.1) p.2).snd ∧
      S.metricInCoord q (α p) (αt p) (αt p) = 0 ∧
      (p.2 ∈ Icc (0 : ℝ) b → S.metricInCoord q (α p) (αs p) (αt p) = 0) := by
    intro p hp
    have hmem := hr_loc_sub hp
    have hsrc : γ p ∈ (chartAt H q).source := hmem.2.1
    have hbase : γ p ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc
    have hφ_md : HasMFDerivAt I 𝓘(ℝ, E) φ (γ p) (e.continuousLinearMapAt ℝ (γ p)) := by
      refine (hasMFDerivAt_extChartAt (I := I) hsrc).congr_mfderiv ?_
      ext z
      rw [mfderiv_chartAt_eq_tangentCoordChange hsrc,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc]
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp isOpen_ball p hp
    have hmem_t : ∀ t' ∈ ball p.2 ρ, (p.1, t') ∈ ball ((0 : ℝ), t₁) r_loc := fun t' ht' ↦
      hρsub (by rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hρ,
        by simpa [mem_ball] using ht'⟩)
    have hsrc_t : ∀ t' ∈ ball p.2 ρ, (S.maxGeo (v₀ p.1) t').proj ∈ (chartAt H q).source :=
      fun t' ht' ↦
      (hr_loc_sub (hmem_t t' ht')).2.1
    have hdom_t : ball p.2 ρ ⊆ S.geoDomain (v₀ p.1) := fun t' ht' ↦ by
      have h1 := (hr_loc_sub (hmem_t t' ht')).1
      have hpt : (p.1, t') ∈ Us ×ˢ Ut := ⟨(hε₀_sub p.1 h1.1).1, h1.2⟩
      exact (hprod_sub hpt).2
    obtain ⟨hα_geo, _⟩ := (S.isGeodesicVelocityCurveOn_iff_coord isOpen_ball.uniqueDiffOn hsrc_t).mp
      ((S.isGeodesicVelocityCurveOn_maxGeo (v₀ p.1)).mono hdom_t)
    have hαt_eq : αt p = e.continuousLinearMapAt ℝ (γ p) (S.maxGeo (v₀ p.1) p.2).snd :=
      ((hα_geo p.2 (mem_ball_self hρ)).hasDerivAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).deriv
    have hφ_inv : φ.symm (α p) = γ p := φ.left_inv (by simpa [φ, extChartAt_source] using hsrc)
    have hsym_t : e.symmL ℝ (φ.symm (α p)) (αt p) = (S.maxGeo (v₀ p.1) p.2).snd := by
      rw [hφ_inv, hαt_eq, Trivialization.symmL_apply e hbase,
        e.continuousLinearMapAt_apply_of_mem ℝ hbase, e.symm_apply_apply_mk hbase]
    have hnull_p : S.metricInCoord q (α p) (αt p) (αt p) = 0 := by
      rw [S.metricInCoord_apply, hsym_t, hφ_inv]
      have hp1_in : p.1 ∈ Ioo (-ε) ε := (hε₀_sub p.1 hmem.1.1).2
      exact (g_maxGeo_const (S :=
        S) (v₀ p.1) (hdom_t (mem_ball_self hρ))).trans (hv₀_null p.1 hp1_in).1.2
    refine ⟨hmem.2.2, hαt_eq, hnull_p, fun hp2 ↦ ?_⟩
    have hγ_s_md : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s' ↦ γ (s', p.2)) p.1 := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s' ↦ (s', p.2)) p.1 := by
        rw [contMDiffAt_iff_contDiffAt]; exact contDiffAt_id.prodMk contDiffAt_const
      exact ((hγ_sm.contMDiffAt ((isOpen_Ioo.prod hUt_open).mem_nhds hmem.1)).comp p.1
        h1).mdifferentiableAt
        (by simp)
    have hαs_eq : αs p = e.continuousLinearMapAt ℝ (γ p) (mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦
      γ (s', p.2)) p.1 (1 : ℝ)) := by
      have hfd : HasFDerivAt (fun s' ↦ α (s', p.2))
          ((e.continuousLinearMapAt ℝ (γ p)).comp (mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦
            γ (s', p.2)) p.1)) p.1 :=
        hasMFDerivAt_iff_hasFDerivAt.mp (hφ_md.comp p.1 hγ_s_md.hasMFDerivAt)
      exact hfd.hasDerivAt.deriv
    have hsym_s : e.symmL ℝ (φ.symm (α p)) (αs p) = mfderiv 𝓘(ℝ, ℝ) I (fun s' ↦
      γ (s', p.2)) p.1 (1 : ℝ) := by
      rw [hφ_inv, hαs_eq, Trivialization.symmL_apply e hbase,
        e.continuousLinearMapAt_apply_of_mem ℝ hbase, e.symm_apply_apply_mk hbase]
    rw [S.metricInCoord_apply, hsym_s, hsym_t, hφ_inv]
    exact hH_zero p.1 hmem.1.1 p.2 hp2
  have hα0t1 : α (0, t₁) = x₀ := by dsimp [α, x₀, γ, q]; rw [hmax_eq_u t₁ ⟨ht₁0.le, ht₁b.le⟩]
  have hαt0t1 : αt (0, t₁) = T₀ := by
    have h := (hα_ball_props (0, t₁) (mem_ball_self hr_loc)).2.1
    dsimp only [γ, T₀, q] at h ⊢
    rw [hmax_eq_u t₁ ⟨ht₁0.le, ht₁b.le⟩] at h
    exact h
  have hJ'_orth : S.metricInCoord q x₀ J' T₀ = 0 := by
    have hα_at := hα_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr_loc))
    obtain ⟨hα_s, _, hαs_t, hαt_s, _⟩ := contDiffAt_prod_partials hα_at
    have hJ'_eq : J' = fderiv ℝ (fderiv ℝ α) (0, t₁) (0, 1) (1, 0) := hαs_t.deriv
    have hα_s0 : HasDerivAt (fun s' ↦ α (s', t₁)) 0 (0 : ℝ) := by
      have h : HasDerivAt (fun s' ↦ α (s', t₁)) (αs (0, t₁)) (0 : ℝ) := hα_s
      rwa [hJ0] at h
    rw [← hJ'_eq] at hαt_s
    have hds :=
      hasDerivAt_metricInCoord (S := S) (q := q) (mem_extChartAt_target q) hα0t1 hα_s0 hαt_s hαt_s
    have h0_ev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] fun s' ↦
      S.metricInCoord q (α (s', t₁)) (αt (s', t₁)) (αt (s', t₁)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_loc)] with s' hs'
      have hp : (s', t₁) ∈ ball ((0 : ℝ), t₁) r_loc := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa [mem_ball] using hs', by simpa using hr_loc⟩
      exact (hα_ball_props (s', t₁) hp).2.2.1.symm
    have huniq := (hds.congr_of_eventuallyEq h0_ev).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hαt_eq' : (fun p : ℝ × ℝ ↦ deriv (fun t' ↦ α (p.1, t')) p.2) (0, t₁) = T₀ := hαt0t1
    rw [hαt_eq', map_zero, zero_apply, add_zero, S.metricInCoord_symm q x₀ T₀ J'] at huniq
    linarith
  have hJ'_pos : 0 < S.metricInCoord q x₀ J' J' := by
    have hq_base : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
    have hnull_t1 : S.IsFutureNull q (u t₁).snd := by
      have h0n : S.IsFutureNull (u 0).proj (u 0).snd := by
        have aux : ∀ {a₁ a₂ : TangentBundle I M}, a₁ = a₂ → S.IsFutureNull a₁.proj a₁.snd →
            S.IsFutureNull a₂.proj a₂.snd := by rintro _ _ rfl h; exact h
        exact aux hv₀_0 (hv₀_null 0 ⟨by linarith, hε⟩)
      exact S.isFutureNull_of_isGeodesicVelocityCurveOn hb hgeo h0n ⟨ht₁0.le, ht₁b.le⟩
    have hsym_T : e.symmL ℝ q T₀ = (u t₁).snd := by
      dsimp only [T₀]
      rw [Trivialization.symmL_apply e hq_base, e.continuousLinearMapAt_apply_of_mem ℝ hq_base]
      exact e.symm_apply_apply_mk hq_base _
    have hvk : S.g q (e.symmL ℝ q J') (u t₁).snd = 0 := by
      rw [← hsym_T]
      have h := hJ'_orth
      rw [S.metricInCoord_apply] at h
      have hinv : (extChartAt I q).symm x₀ = q := extChartAt_to_inv q
      rwa [hinv] at h
    have hnot : ∀ k : ℝ, e.symmL ℝ q J' ≠ k • (u t₁).snd := fun k hk ↦ hDJ_not_prop k (by
      have h1 := congrArg (e.continuousLinearMapAt ℝ q) hk
      rw [map_smul, Trivialization.symmL_apply e hq_base,
        e.continuousLinearMapAt_apply_of_mem ℝ hq_base, e.apply_mk_symm hq_base] at h1
      exact h1)
    have hpos := g_pos_of_g_futureNull_eq_zero hnull_t1 hvk hnot
    rw [S.metricInCoord_apply]
    have hinv : (extChartAt I q).symm x₀ = q := extChartAt_to_inv q
    rwa [hinv]
  let Ψ : E × E → E := fun p ↦ (W.Φ 1 (p.1, W.log p.1 p.2)).2
  have hΨ_contDiffAt : ∀ {a b' : E}, a ∈ ball x₀ r_sym → b' ∈ ball x₀ r_sym →
    ContDiffAt ℝ ∞ Ψ (a, b') := by
    intro a b' ha hb'
    have hΦ1_sm : ContDiffOn ℝ ∞ (fun p : E × E ↦
      (W.Φ 1 p).2) (ball x₀ W.rBall ×ˢ ball (0 : E) W.δVel) :=
      contDiff_snd.comp_contDiffOn (W.Φ_contDiff.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun p hp ↦ ⟨⟨by norm_num, by norm_num⟩, hp⟩))
    have hlog_mem := W.log_mem_ball a b' (hr_sym_sub ha) (hr_sym_sub hb')
    have hΦ1_at : ContDiffAt ℝ ∞ (fun p : E × E ↦ (W.Φ 1 p).2) (a, W.log a b') := by
      have h1 : dist a x₀ < W.rBall := mem_ball.mp (W.eucBall_subset (hr_sym_sub ha))
      have h2 : dist (W.log a b') 0 < W.δVel := mem_ball.mp hlog_mem
      set ρ' : ℝ := min (W.rBall - dist a x₀) (W.δVel - dist (W.log a b') 0)
      have hρ' : 0 < ρ' := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
      refine hΦ1_sm.contDiffAt (Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ') fun p hp ↦ ?_)
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp
      refine ⟨?_, ?_⟩
      · rw [mem_ball]; linarith [dist_triangle p.1 a x₀, hp.1.trans_le (min_le_left _ _)]
      · rw [mem_ball]; linarith [dist_triangle p.2 (W.log a b') 0, hp.2.trans_le (min_le_right _ _)]
    have hlog_at : ContDiffAt ℝ ∞ (fun p : E × E ↦ (p.1, W.log p.1 p.2)) (a, b') := by
      have h1 : dist a x₀ < r_sym := mem_ball.mp ha
      have h2 : dist b' x₀ < r_sym := mem_ball.mp hb'
      set ρ' : ℝ := min (r_sym - dist a x₀) (r_sym - dist b' x₀)
      have hρ' : 0 < ρ' := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
      refine (contDiffOn_fst.prodMk W.log_contDiff).contDiffAt
        (Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ') fun p hp ↦ ?_)
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp
      refine ⟨hr_sym_sub ?_, hr_sym_sub ?_⟩
      · rw [mem_ball]; linarith [dist_triangle p.1 a x₀, hp.1.trans_le (min_le_left _ _)]
      · rw [mem_ball]; linarith [dist_triangle p.2 b' x₀, hp.2.trans_le (min_le_right _ _)]
    exact hΦ1_at.comp (f := fun p : E × E ↦ (p.1, W.log p.1 p.2)) (a, b') hlog_at
  have hΨ_at : ContDiffAt ℝ ∞ Ψ (x₀, x₀) :=
    hΨ_contDiffAt (mem_ball_self hr_sym) (mem_ball_self hr_sym)
  have hD2Ψ_cont : ContinuousAt (fun p : E × E ↦
    (fderiv ℝ Ψ p).comp (ContinuousLinearMap.inr ℝ E E)) (x₀, x₀) := by
    have hDF : ContinuousAt (fderiv ℝ Ψ) (x₀, x₀) :=
      (hΨ_at.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv (by simp)
    exact ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
      (ContinuousLinearMap.inr ℝ E E)).continuous.continuousAt.comp hDF
  have hD2Ψ_0 : (fderiv ℝ Ψ (x₀,
    x₀)).comp (ContinuousLinearMap.inr ℝ E E) = ContinuousLinearMap.id ℝ E := by
    have h1 := (hΨ_at.differentiableAt (by simp)).hasFDerivAt.comp x₀
      ((hasFDerivAt_const (𝕜 := ℝ) x₀ x₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) x₀))
    have hEq := h1.unique W.hasFDerivAt_arrivalVel_center
    ext v
    have hv := congrArg (fun L : E →L[ℝ] E ↦ L v) hEq
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hv
  -- Shrink `δ_max > 0` so for all `δ ∈ (0, δ_max]`:
  -- (a) `t₁ - δ > 0`, `t₁ + δ < b`, `δ < r_loc / 2`,
  -- (b) `2 * δ * ‖T₀‖ < W.δVel` and `W.log (α(0, t₁ + δ)) (α(0, t₁ - δ)) = -(2 * δ) • αt(0, t₁ +
  -- δ)`?
  -- Even cleaner: by continuity of `t ↦ (2 * δ) • αt(0, t)`, for small `δ > 0`,
  -- `2 * δ • αt(0, t₁ - δ) ∈ ball 0 W.δVel`, so `W.log (α(0, t₁ - δ)) (α(0, t₁ + δ)) = (2 * δ) •
  -- αt(0, t₁ - δ)`
  -- AND by `radialGeoVel_reverse`, `Ψ(α(0, t₁ + δ), α(0, t₁ - δ)) = -(2 * δ) • αt(0, t₁ - δ)`.
  set δ_max : ℝ := min (t₁ / 2) (min ((b - t₁) / 2) (r_loc / 2))
  have hδ_max_pos : 0 < δ_max :=
    lt_min (half_pos ht₁0) (lt_min (half_pos (sub_pos.mpr ht₁b)) (half_pos hr_loc))
  have hα_t_cont : ContinuousAt (fun t ↦ αt (0, t)) t₁ := by
    have hα_at := hα_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr_loc))
    have hDF_c : ContinuousAt (fderiv ℝ α) (0, t₁) :=
      (hα_at.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv (by simp)
    have hαt_ev : (fun t ↦ αt (0, t)) =ᶠ[𝓝 t₁] fun t ↦ fderiv ℝ α (0, t) (0, 1) := by
      have hev := (hα_at.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
      filter_upwards [((continuousAt_const.prodMk continuousAt_id).eventually hev).mono
        fun _ h ↦ h.differentiableAt (by simp)] with t ht
      exact (ht.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_prodMk (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id t))).deriv
    have h1 : ContinuousAt (fun t ↦ fderiv ℝ α (0, t) (0, 1)) t₁ :=
      ((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).continuous.continuousAt.comp hDF_c).comp
        (continuousAt_const.prodMk continuousAt_id)
    exact h1.congr hαt_ev.symm
  -- Helper: for all small `δ > 0`, `Ψ (α (0, t₁ + δ), α (0, t₁ - δ)) = -(2 * δ) • αt (0, t₁ - δ)`.
  have hΨ_ev : ∀ᶠ δ in 𝓝[Ioi (0 : ℝ)] (0 : ℝ),
      δ < δ_max ∧
      (2 * δ) • αt (0, t₁ - δ) ∈ ball (0 : E) W.δVel ∧
      W.log (α (0, t₁ - δ)) (α (0, t₁ + δ)) = (2 * δ) • αt (0, t₁ - δ) ∧
      Ψ (α (0, t₁ + δ), α (0, t₁ - δ)) = -(2 * δ) • αt (0, t₁ - δ) := by
    have h1 : ∀ᶠ δ in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), δ < δ_max :=
      (gt_mem_nhds hδ_max_pos).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ δ in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), (2 * δ) • αt (0, t₁ - δ) ∈ ball (0 : E) W.δVel := by
      have hsub_c : ContinuousAt (fun δ : ℝ ↦ t₁ - δ) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      have hαt_sub : ContinuousAt (fun δ : ℝ ↦ αt (0, t₁ - δ)) 0 :=
        (show ContinuousAt (fun t ↦ αt (0, t)) (t₁ - 0) by rwa [sub_zero]).comp hsub_c
      have hc : ContinuousAt (fun δ : ℝ ↦ (2 * δ) • αt (0, t₁ - δ)) 0 :=
        ((continuous_const.mul continuous_id).continuousAt).smul hαt_sub
      have hb0 : ball (0 : E) W.δVel ∈ 𝓝 ((2 * (0 : ℝ)) • αt (0, t₁ - 0)) := by
        rw [mul_zero, zero_smul]; exact isOpen_ball.mem_nhds (mem_ball_self W.hδVel)
      exact (hc.eventually hb0).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h1, h2] with δ hδ0 hδm hball2
    have hδ_pos : 0 < δ := hδ0
    refine ⟨hδm, hball2, ?_⟩
    have hδ_lt_r : δ < r_loc / 2 := hδm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hp_minus : (0, t₁ - δ) ∈ ball ((0 : ℝ), t₁) r_loc := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hr_loc, by
        rw [Real.dist_eq, show t₁ - δ - t₁ = -δ by ring, abs_neg, abs_of_pos hδ_pos]; linarith⟩
    have hp_plus : (0, t₁ + δ) ∈ ball ((0 : ℝ), t₁) r_loc := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hr_loc, by
        rw [Real.dist_eq, show t₁ + δ - t₁ = δ by ring, abs_of_pos hδ_pos]; linarith⟩
    have hx_sym := (hα_ball_props (0, t₁ - δ) hp_minus).1
    have hy_sym := (hα_ball_props (0, t₁ + δ) hp_plus).1
    have hx_c := hr_sym_sub hx_sym
    have hy_c := hr_sym_sub hy_sym
    have hlog_δ : W.log (α (0, t₁ - δ)) (α (0, t₁ + δ)) = (2 * δ) • αt (0, t₁ - δ) := by
      set x := α (0, t₁ - δ)
      set v := (2 * δ) • αt (0, t₁ - δ)
      have hz_xv : (x, v) ∈ ball x₀ W.rBall ×ˢ ball (0 : E) W.δVel :=
        ⟨W.eucBall_subset hx_c, hball2⟩
      have hgeo_sc : S.IsGeodesicVelocityCurveOn
          (fun r ↦ (⟨(S.maxGeo (v₀ 0) (2 * δ * r + (t₁ - δ))).proj,
            (2 * δ) • (S.maxGeo (v₀ 0) (2 * δ * r +
              (t₁ - δ))).snd⟩ : TangentBundle I M)) (Icc 0 1) := by
        have h1 :=
          S.isGeodesicVelocityCurveOn_comp_affine (S.isGeodesicVelocityCurveOn_maxGeo (v₀ 0)) (2 *
          δ) (t₁ - δ)
        refine h1.mono fun r hr ↦ ?_
        change 2 * δ * r + (t₁ - δ) ∈ S.geoDomain (v₀ 0)
        refine hv₀_dom 0 ⟨by linarith, hε⟩ ⟨?_, ?_⟩
        · have hle : δ ≤ t₁ / 2 := hδm.le.trans (min_le_left _ _)
          have h0 : 0 ≤ 2 * δ * r := mul_nonneg (mul_nonneg two_pos.le (le_of_lt hδ0)) hr.1
          linarith
        · have hle : δ ≤ (b - t₁) / 2 := hδm.le.trans ((min_le_right _ _).trans (min_le_left _ _))
          have h1 : 2 * δ * r ≤ 2 * δ := by nlinarith [hr.2, hδ0]
          linarith
      have hgeo_Φ : S.IsGeodesicVelocityCurveOn
          (fun r ↦
            (⟨φ.symm (W.Φ r (x, v)).1, e.symmL ℝ (φ.symm (W.Φ r (x, v)).1) (W.Φ r (x, v)).2⟩ :
            TangentBundle I M)) (Icc 0 1) := by
        have hsrc : ∀ r ∈ Icc (0 : ℝ) 1, φ.symm (W.Φ r (x, v)).1 ∈ (chartAt H q).source :=
          fun r hr ↦ by
          simpa [φ, extChartAt_source] using φ.map_target
            (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz_xv).1
        rw [S.isGeodesicVelocityCurveOn_iff_coord (uniqueDiffOn_Icc zero_lt_one) hsrc]
        have hα_eq : ∀ r ∈ Icc (0 : ℝ) 1, φ (φ.symm (W.Φ r (x, v)).1) = (W.Φ r (x, v)).1 :=
          fun r hr ↦
          φ.right_inv (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz_xv).1
        have hv_eq : ∀ r ∈ Icc (0 : ℝ) 1,
            e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (x, v)).1)
              (e.symmL ℝ (φ.symm (W.Φ r (x, v)).1) (W.Φ r (x, v)).2) = (W.Φ r (x, v)).2 :=
                fun r hr ↦ by
          have hbase : φ.symm (W.Φ r (x, v)).1 ∈ e.baseSet := by
            simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc r hr
          rw [Trivialization.symmL_apply e hbase, e.continuousLinearMapAt_apply_of_mem ℝ hbase,
            e.apply_mk_symm hbase]
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · exact (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r
            (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz_xv).2).hasDerivWithinAt.congr
            (fun s hs ↦ hα_eq s hs) (hα_eq r hr)).congr_deriv (hv_eq r hr).symm
        · refine (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt r
            (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz_xv).2).hasDerivWithinAt.congr
            (fun s hs ↦ hv_eq s hs) (hv_eq r hr)).congr_deriv ?_
          change -S.christoffel q (W.Φ r (x, v)).1 (W.Φ r (x, v)).2 (W.Φ r (x, v)).2 =
            -S.christoffel q (φ (φ.symm (W.Φ r (x, v)).1))
              (e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (x, v)).1)
                (e.symmL ℝ (φ.symm (W.Φ r (x, v)).1) (W.Φ r (x, v)).2))
              (e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (x, v)).1)
                (e.symmL ℝ (φ.symm (W.Φ r (x, v)).1) (W.Φ r (x, v)).2))
          rw [hα_eq r hr, hv_eq r hr]
      have hmatch0 : (⟨φ.symm (W.Φ 0 (x, v)).1,
        e.symmL ℝ (φ.symm (W.Φ 0 (x, v)).1) (W.Φ 0 (x, v)).2⟩ :
          TangentBundle I M) =
          ⟨(S.maxGeo (v₀ 0) (2 * δ * 0 + (t₁ - δ))).proj,
            (2 * δ) • (S.maxGeo (v₀ 0) (2 * δ * 0 + (t₁ - δ))).snd⟩ := by
        rw [W.Φ_zero _ hz_xv, mul_zero, zero_add]
        have hsrc_m : γ (0, t₁ - δ) ∈ (chartAt H q).source := (hr_loc_sub hp_minus).2.1
        have hbase_m : γ (0, t₁ - δ) ∈ e.baseSet := by
          simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc_m
        have hx_inv : φ.symm x = (S.maxGeo (v₀ 0) (t₁ - δ)).proj :=
          φ.left_inv (by simpa [φ, extChartAt_source] using hsrc_m)
        have hsym_v : e.symmL ℝ (S.maxGeo (v₀ 0) (t₁ - δ)).proj v =
          (2 * δ) • (S.maxGeo (v₀ 0) (t₁ - δ)).snd := by
          dsimp only [v]; rw [map_smul, (hα_ball_props (0, t₁ - δ) hp_minus).2.1]
          rw [Trivialization.symmL_apply e hbase_m, e.continuousLinearMapAt_apply_of_mem ℝ hbase_m,
            e.symm_apply_apply_mk hbase_m]
        refine TotalSpace.ext hx_inv ?_
        have hcast : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (z₁ : TangentSpace I a₁) (z₂ : TangentSpace I a₂),
            (h ▸ z₁) = z₂ → HEq z₁ z₂ := by rintro a₁ _ rfl z₁ _ rfl; exact HEq.rfl
        refine hcast hx_inv _ _ ?_
        have htr : ∀ {a b : M} (h : a = b), h ▸ e.symmL ℝ a v = e.symmL ℝ b v := by
          rintro a _ rfl; rfl
        rw [htr hx_inv, hsym_v]
      have hEq1 := congrArg TotalSpace.proj
        (S.isGeodesicVelocityCurveOn_unique isPreconnected_Icc (uniqueDiffOn_Icc zero_lt_one)
          hgeo_Φ hgeo_sc ⟨le_rfl, zero_le_one⟩ hmatch0 ⟨zero_le_one, le_rfl⟩)
      dsimp only at hEq1
      have harg : 2 * δ * 1 + (t₁ - δ) = t₁ + δ := by ring
      rw [harg] at hEq1
      have hΦ1_eq : (W.Φ 1 (x, v)).1 = α (0, t₁ + δ) := by
        have h1 := congrArg φ hEq1
        rwa [φ.right_inv (W.Φ_ode 1 ⟨by norm_num, by norm_num⟩ _ hz_xv).1] at h1
      have h := W.log_exp x v hx_c hball2 (by rwa [hΦ1_eq])
      rwa [hΦ1_eq] at h
    have hrev := W.radialGeoVel_reverse hx_c hy_c (hrev_ball _ hx_sym _ hy_sym)
    refine ⟨hlog_δ, ?_⟩
    have h := congrArg Neg.neg hrev.1
    rw [neg_neg, hlog_δ] at h
    rw [neg_smul]
    exact h.symm
  -- Step 5: Compute the exact 2nd derivative `f''_δ(0)` for small `δ > 0` and show `f''_δ(0) / δ² →
  -- -2 G(x₀)(J', J') < 0`.
  -- Let `x_δ := α(0, t₁ - δ)`, `y_δ := α(0, t₁ + δ)`, `J_δ := αs(0, t₁ - δ)`, `T_δ := αt(0, t₁ -
  -- δ)`,
  -- `DJ_δ := deriv (fun t ↦ αs (0, t)) (t₁ - δ) + Γ(x_δ)(T_δ, J_δ)`.
  -- Define `sec_term(δ) := 2 * G(x_δ)(D_x Ψ(y_δ, x_δ) J_δ + Γ(x_δ)(J_δ, -(2 δ) T_δ), J_δ) + 4 * δ *
  -- G(x_δ)(DJ_δ, J_δ)`.
  let x_of : ℝ → E := fun δ ↦ α (0, t₁ - δ)
  let y_of : ℝ → E := fun δ ↦ α (0, t₁ + δ)
  let J_of : ℝ → E := fun δ ↦ αs (0, t₁ - δ)
  let T_of : ℝ → E := fun δ ↦ αt (0, t₁ - δ)
  let DJ_of : ℝ → E :=
    fun δ ↦ deriv (fun t ↦ αs (0, t)) (t₁ - δ) + S.christoffel q (x_of δ) (T_of δ) (J_of δ)
  let Q2 : ℝ → ℝ := fun δ ↦
    2 * S.metricInCoord q (x_of δ)
      (((fderiv ℝ Ψ (y_of δ, x_of δ)) (0,
        J_of δ)) + S.christoffel q (x_of δ) (J_of δ) (-(2 * δ) • T_of δ))
      (J_of δ) +
    4 * δ * S.metricInCoord q (x_of δ) (DJ_of δ) (J_of δ)
  -- First prove: `Q2 δ / δ ^ 2 → -2 * S.metricInCoord q x₀ J' J'` as `δ → 0⁺`.
  have hQ2_lim : Tendsto (fun δ : ℝ ↦ Q2 δ / δ ^ 2) (𝓝[Ioi (0 : ℝ)] 0)
      (𝓝 (-2 * S.metricInCoord q x₀ J' J')) := by
    have hα_at := hα_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr_loc))
    have hx_lim : Tendsto x_of (𝓝[Ioi (0 : ℝ)] 0) (𝓝 x₀) := by
      have hp_c : ContinuousAt (fun δ : ℝ ↦ ((0 : ℝ), t₁ - δ)) 0 :=
        continuous_const.continuousAt.prodMk (continuous_const.sub continuous_id).continuousAt
      have hc : ContinuousAt x_of 0 :=
        ContinuousAt.comp (g := α) (f := fun δ : ℝ ↦ ((0 : ℝ), t₁ - δ))
          (by rw [sub_zero]; exact hα_at.continuousAt) hp_c
      have h0 : x_of 0 = x₀ := by dsimp [x_of]; rw [sub_zero]; exact hα0t1
      exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    have hy_lim : Tendsto y_of (𝓝[Ioi (0 : ℝ)] 0) (𝓝 x₀) := by
      have hp_c : ContinuousAt (fun δ : ℝ ↦ ((0 : ℝ), t₁ + δ)) 0 :=
        continuous_const.continuousAt.prodMk (continuous_const.add continuous_id).continuousAt
      have hc : ContinuousAt y_of 0 :=
        ContinuousAt.comp (g := α) (f := fun δ : ℝ ↦ ((0 : ℝ), t₁ + δ))
          (by rw [add_zero]; exact hα_at.continuousAt) hp_c
      have h0 : y_of 0 = x₀ := by dsimp [y_of]; rw [add_zero]; exact hα0t1
      exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    have hT_lim : Tendsto T_of (𝓝[Ioi (0 : ℝ)] 0) (𝓝 T₀) := by
      have hsub_c : ContinuousAt (fun δ : ℝ ↦ t₁ - δ) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      have hc : ContinuousAt T_of 0 :=
        (show ContinuousAt (fun t ↦ αt (0, t)) (t₁ - 0) by rwa [sub_zero]).comp hsub_c
      have h0 : T_of 0 = T₀ := by dsimp [T_of]; rw [sub_zero]; exact hαt0t1
      exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    have hαs_c1 : ContDiffAt ℝ 2 (fun t ↦ αs (0, t)) t₁ := by
      have hDF2 : ContDiffAt ℝ 2 (fderiv ℝ α) (0, t₁) :=
        (hα_at.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 2) (by norm_num)
      have hαs_ev : (fun t ↦ αs (0, t)) =ᶠ[𝓝 t₁] fun t ↦ fderiv ℝ α (0, t) (1, 0) := by
        have hev := (hα_at.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
        filter_upwards [((continuousAt_const.prodMk continuousAt_id).eventually hev).mono
          fun _ h ↦ h.differentiableAt (by simp)] with t ht
        exact (ht.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hasDerivAt_prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) t))).deriv
      have h1 : ContDiffAt ℝ 2 (fun t ↦ fderiv ℝ α (0, t) (1, 0)) t₁ :=
        ((ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).contDiff.contDiffAt.comp _ hDF2).comp t₁
          (contDiffAt_const.prodMk contDiffAt_id)
      exact h1.congr_of_eventuallyEq hαs_ev
    have hJ_slope : Tendsto (fun δ : ℝ ↦ δ⁻¹ • J_of δ) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (-J')) := by
      have hd : HasDerivAt J_of (-J') (0 : ℝ) := by
        have h1 : HasDerivAt (fun t ↦ αs (0, t)) J' (t₁ - 0) := by
          rw [sub_zero]; exact (hαs_c1.differentiableAt (by norm_num)).hasDerivAt
        have h2 : HasDerivAt (fun δ : ℝ ↦ t₁ - δ) (-1) (0 : ℝ) :=
          ((hasDerivAt_const (0 : ℝ) t₁).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
        exact (h1.scomp (0 : ℝ) h2).congr_deriv (by simp)
      have h0 : J_of 0 = 0 := by dsimp [J_of]; rw [sub_zero]; exact hJ0
      have hsub : Ioi (0 : ℝ) ⊆ univ \ {0} := fun r hr ↦ ⟨mem_univ r, hr.ne'⟩
      have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).mono_left
        (nhdsWithin_mono 0 hsub)
      refine htend.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ _ ↦ ?_)
      simp [slope, h0, vsub_eq_sub]
    have hJ_zero_lim : Tendsto J_of (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
      have hsub_c : ContinuousAt (fun δ : ℝ ↦ t₁ - δ) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      have hc : ContinuousAt J_of 0 :=
        (show ContinuousAt (fun t ↦
          αs (0, t)) (t₁ - 0) by rw [sub_zero]; exact hαs_c1.continuousAt).comp hsub_c
      have h0 : J_of 0 = 0 := by dsimp [J_of]; rw [sub_zero]; exact hJ0
      exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    have hDJ_lim : Tendsto DJ_of (𝓝[Ioi (0 : ℝ)] 0) (𝓝 J') := by
      have h1 : Tendsto (fun δ ↦ deriv (fun t ↦ αs (0, t)) (t₁ - δ)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 J') := by
        have hfc : ContinuousAt (fderiv ℝ (fun t ↦ αs (0, t))) t₁ :=
          (hαs_c1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuousAt_fderiv (by simp)
        have hdc : ContinuousAt (deriv (fun t ↦ αs (0, t))) t₁ := by
          have h := ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous.continuousAt).comp hfc
          exact h.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
        have hsub_c : ContinuousAt (fun δ : ℝ ↦ t₁ - δ) 0 :=
          (continuous_const.sub continuous_id).continuousAt
        have hc : ContinuousAt (fun δ ↦ deriv (fun t ↦ αs (0, t)) (t₁ - δ)) 0 :=
          (show ContinuousAt (deriv (fun t ↦ αs (0, t))) (t₁ - 0) by rwa [sub_zero]).comp hsub_c
        have h0 : deriv (fun t ↦ αs (0, t)) (t₁ - 0) = J' := by rw [sub_zero]
        exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
      -- `S.christoffel q (x_of δ) (T_of δ) (J_of δ) → S.christoffel q x₀ T₀ 0 = 0` via basis
      -- expansion.
      have hΓ_lim : Tendsto (fun δ ↦
        S.christoffel q (x_of δ) (T_of δ) (J_of δ)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
        let bas := Module.finBasis ℝ E
        have hexp (z u₁ u₂ : E) : S.christoffel q z u₁ u₂ =
            ∑ i, ∑ j, (bas.repr u₁ i * bas.repr u₂ j) • S.christoffel q z (bas i) (bas j) := by
          conv_lhs => rw [← bas.sum_repr u₁, ← bas.sum_repr u₂]
          simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_smul, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
        have hEq : (fun δ ↦ S.christoffel q (x_of δ) (T_of δ) (J_of δ)) =
            fun δ ↦ ∑ i, ∑ j, (bas.repr (T_of δ) i * bas.repr (J_of δ) j) •
              S.christoffel q (x_of δ) (bas i) (bas j) := funext fun δ ↦ hexp _ _ _
        rw [hEq]
        have h0sum : (0 : E) = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            (bas.repr T₀ i * bas.repr (0 : E) j) • S.christoffel q x₀ (bas i) (bas j) := by simp
        rw [h0sum]
        refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
        have hi :=
          ((LinearMap.toContinuousLinearMap (bas.coord i)).continuous.tendsto T₀).comp hT_lim
        have hj :=
          ((LinearMap.toContinuousLinearMap (bas.coord j)).continuous.tendsto (0 : E)).comp
          hJ_zero_lim
        have hΓij : Tendsto (fun δ ↦ S.christoffel q (x_of δ) (bas i) (bas j)) (𝓝[Ioi (0 : ℝ)] 0)
            (𝓝 (S.christoffel q x₀ (bas i) (bas j))) :=
          ((((((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := bas i))).clm_apply
            (contDiffOn_const (c := bas j))).continuousOn).continuousAt
            ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))).tendsto).comp hx_lim
        exact (hi.mul hj).smul hΓij
      simpa [DJ_of, add_zero] using h1.add hΓ_lim
    -- `D_x Ψ(y_of δ, x_of δ) (δ⁻¹ • J_of δ) → id_E (-J') = -J'`.
    have hD2Ψ_lim : Tendsto (fun δ : ℝ ↦ (fderiv ℝ Ψ (y_of δ, x_of δ)) (0, δ⁻¹ • J_of δ))
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (-J')) := by
      have hL_lim : Tendsto (fun δ : ℝ ↦
        (fderiv ℝ Ψ (y_of δ, x_of δ)).comp (ContinuousLinearMap.inr ℝ E E))
          (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (ContinuousLinearMap.id ℝ E)) :=
        (hD2Ψ_0 ▸ hD2Ψ_cont.tendsto).comp (hy_lim.prodMk_nhds hx_lim)
      have h :=
        (isBoundedBilinearMap_apply.continuous.tendsto (ContinuousLinearMap.id ℝ E, -J')).comp
        (hL_lim.prodMk_nhds hJ_slope)
      have hEq : ((fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) ∘
          fun δ ↦
            ((fderiv ℝ Ψ (y_of δ, x_of δ)).comp (ContinuousLinearMap.inr ℝ E E), δ⁻¹ • J_of δ)) =
          fun δ ↦ (fderiv ℝ Ψ (y_of δ, x_of δ)) (0, δ⁻¹ • J_of δ) := funext fun _ ↦ rfl
      rw [hEq] at h
      simpa using h
    -- `S.christoffel q (x_of δ) (δ⁻¹ • J_of δ) (-(2 * δ) • T_of δ) → 0`.
    have hΓ2_lim : Tendsto (fun δ : ℝ ↦ S.christoffel q (x_of δ) (δ⁻¹ • J_of δ) (-(2 * δ) • T_of δ))
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
      let bas := Module.finBasis ℝ E
      have hexp (z u₁ u₂ : E) : S.christoffel q z u₁ u₂ =
          ∑ i, ∑ j, (bas.repr u₁ i * bas.repr u₂ j) • S.christoffel q z (bas i) (bas j) := by
        conv_lhs => rw [← bas.sum_repr u₁, ← bas.sum_repr u₂]
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
      have hEq : (fun δ : ℝ ↦ S.christoffel q (x_of δ) (δ⁻¹ • J_of δ) (-(2 * δ) • T_of δ)) =
          fun δ ↦ ∑ i, ∑ j, (bas.repr (δ⁻¹ • J_of δ) i * bas.repr (-(2 * δ) • T_of δ) j) •
            S.christoffel q (x_of δ) (bas i) (bas j) := funext fun δ ↦ hexp _ _ _
      rw [hEq]
      have h2δT : Tendsto (fun δ : ℝ ↦ -(2 * δ) • T_of δ) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
        have h0 : (-(2 * (0 : ℝ))) • T₀ = 0 := by simp
        rw [← h0]
        exact ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).neg).smul hT_lim
      have h0sum : (0 : E) = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          (bas.repr (-J') i * bas.repr (0 : E) j) • S.christoffel q x₀ (bas i) (bas j) := by simp
      rw [h0sum]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      have hi :=
        ((LinearMap.toContinuousLinearMap (bas.coord i)).continuous.tendsto (-J')).comp hJ_slope
      have hj :=
        ((LinearMap.toContinuousLinearMap (bas.coord j)).continuous.tendsto (0 : E)).comp h2δT
      have hΓij : Tendsto (fun δ ↦ S.christoffel q (x_of δ) (bas i) (bas j)) (𝓝[Ioi (0 : ℝ)] 0)
          (𝓝 (S.christoffel q x₀ (bas i) (bas j))) :=
        ((((((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := bas i))).clm_apply
          (contDiffOn_const (c := bas j))).continuousOn).continuousAt
          ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))).tendsto).comp hx_lim
      exact (hi.mul hj).smul hΓij
    -- Combine both terms via basis expansion of `S.metricInCoord q`.
    have hmetric_lim : ∀ {un wn : ℝ → E} {u' w' : E},
        Tendsto un (𝓝[Ioi (0 : ℝ)] 0) (𝓝 u') → Tendsto wn (𝓝[Ioi (0 : ℝ)] 0) (𝓝 w') →
        Tendsto (fun δ ↦ S.metricInCoord q (x_of δ) (un δ) (wn δ)) (𝓝[Ioi (0 : ℝ)] 0)
          (𝓝 (S.metricInCoord q x₀ u' w')) := by
      intro un wn u' w' hun hwn
      let bas := Module.finBasis ℝ E
      have hexp (z a b' : E) : S.metricInCoord q z a b' =
          ∑ i, ∑ j, (bas.repr a i * bas.repr b' j) * S.metricInCoord q z (bas i) (bas j) := by
        conv_lhs => rw [← bas.sum_repr a, ← bas.sum_repr b']
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hEq : (fun δ ↦ S.metricInCoord q (x_of δ) (un δ) (wn δ)) =
          fun δ ↦ ∑ i, ∑ j, (bas.repr (un δ) i * bas.repr (wn δ) j) *
            S.metricInCoord q (x_of δ) (bas i) (bas j) := funext fun δ ↦ hexp _ _ _
      rw [hEq, hexp x₀ u' w']
      refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      have hi := ((LinearMap.toContinuousLinearMap (bas.coord i)).continuous.tendsto u').comp hun
      have hj := ((LinearMap.toContinuousLinearMap (bas.coord j)).continuous.tendsto w').comp hwn
      have hGij : Tendsto (fun δ ↦ S.metricInCoord q (x_of δ) (bas i) (bas j)) (𝓝[Ioi (0 : ℝ)] 0)
          (𝓝 (S.metricInCoord q x₀ (bas i) (bas j))) :=
        ((((((S.contDiffOn_metricInCoord q).clm_apply (contDiffOn_const (c := bas i))).clm_apply
          (contDiffOn_const (c := bas j))).continuousOn).continuousAt
          ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))).tendsto).comp hx_lim
      exact (hi.mul hj).mul hGij
    have ht1_lim : Tendsto (fun δ : ℝ ↦ 2 * S.metricInCoord q (x_of δ)
        ((fderiv ℝ Ψ (y_of δ, x_of δ)) (0, δ⁻¹ • J_of δ) +
          S.christoffel q (x_of δ) (δ⁻¹ • J_of δ) (-(2 * δ) • T_of δ))
        (δ⁻¹ • J_of δ)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (2 * S.metricInCoord q x₀ (-J') (-J'))) :=
      tendsto_const_nhds.mul (hmetric_lim (by simpa [add_zero] using hD2Ψ_lim.add hΓ2_lim) hJ_slope)
    have ht2_lim : Tendsto (fun δ : ℝ ↦ 4 * S.metricInCoord q (x_of δ) (DJ_of δ) (δ⁻¹ • J_of δ))
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (4 * S.metricInCoord q x₀ J' (-J'))) :=
      tendsto_const_nhds.mul (hmetric_lim hDJ_lim hJ_slope)
    have hsum_lim := ht1_lim.add ht2_lim
    have hval : 2 * S.metricInCoord q x₀ (-J') (-J') + 4 * S.metricInCoord q x₀ J' (-J') =
        -2 * S.metricInCoord q x₀ J' J' := by
      simp only [map_neg, neg_apply]; ring
    rw [hval] at hsum_lim
    refine hsum_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ0 ↦ ?_)
    have hδne : δ ≠ 0 := hδ0.ne'
    dsimp only [Q2]
    have hsm1 : ((0 : E), δ⁻¹ • J_of δ) = δ⁻¹ • ((0 : E), J_of δ) := by ext <;> simp
    simp only [hsm1, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    field_simp [hδne]
  have : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hall_δ : ∀ᶠ δ in 𝓝[Ioi (0 : ℝ)] (0 : ℝ),
      δ ∈ Ioi (0 : ℝ) ∧
      (δ < δ_max ∧ (2 * δ) • αt (0, t₁ - δ) ∈ ball (0 : E) W.δVel ∧
        W.log (α (0, t₁ - δ)) (α (0, t₁ + δ)) = (2 * δ) • αt (0, t₁ - δ) ∧
        Ψ (α (0, t₁ + δ), α (0, t₁ - δ)) = -(2 * δ) • αt (0, t₁ - δ)) ∧
      Q2 δ / δ ^ 2 < 0 := by
    filter_upwards [self_mem_nhdsWithin, hΨ_ev,
      hQ2_lim.eventually (gt_mem_nhds (by linarith : -2 * S.metricInCoord q x₀ J' J' <
        0))] with δ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ0, ⟨hδm, hball2, hlog_δ, hΨ_δ⟩, hQ2_neg⟩ := hall_δ.exists
  have hδ_pos : 0 < δ := hδ0
  have hQ2_lt : Q2 δ < 0 := by
    have hsq : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    rwa [div_lt_iff₀ hsq, zero_mul] at hQ2_neg
  have hδ_lt_r : δ < r_loc / 2 := hδm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hp_minus : (0, t₁ - δ) ∈ ball ((0 : ℝ), t₁) r_loc := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hr_loc, by
      rw [Real.dist_eq, show t₁ - δ - t₁ = -δ by ring, abs_neg, abs_of_pos hδ_pos]; linarith⟩
  have hp_plus : (0, t₁ + δ) ∈ ball ((0 : ℝ), t₁) r_loc := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hr_loc, by
      rw [Real.dist_eq, show t₁ + δ - t₁ = δ by ring, abs_of_pos hδ_pos]; linarith⟩
  have hx_sym := (hα_ball_props (0, t₁ - δ) hp_minus).1
  have hy_sym := (hα_ball_props (0, t₁ + δ) hp_plus).1
  have hx_c := hr_sym_sub hx_sym
  have hy_c := hr_sym_sub hy_sym
  have ht_minus_Icc : t₁ - δ ∈ Icc (0 : ℝ) b :=
    ⟨by linarith [hδm.le.trans (min_le_left _ _)], by linarith [ht₁b]⟩
  have ht_plus_Icc : t₁ + δ ∈ Icc (0 : ℝ) b :=
    ⟨by linarith [ht₁0], by linarith [hδm.le.trans ((min_le_right _ _).trans (min_le_left _ _))]⟩
  let f : ℝ → ℝ := fun s ↦ W.quad (y_of δ) (α (s, t₁ - δ))
  let f' : ℝ → ℝ :=
    fun s ↦ 2 * S.metricInCoord q (α (s, t₁ - δ)) (Ψ (y_of δ, α (s, t₁ - δ))) (αs (s, t₁ - δ))
  have hf_deriv : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (f' s) s := by
    obtain ⟨ρs, hρs, hρs_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (0, t₁ - δ) hp_minus
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρs)] with s hs
    have hps : (s, t₁ - δ) ∈ ball ((0 : ℝ), t₁) r_loc := hρs_sub (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff];
      exact ⟨by simpa [mem_ball] using hs, by simpa using hρs⟩)
    have hαs_c : α (s, t₁ - δ) ∈ W.coordSet := hr_sym_sub (hα_ball_props (s, t₁ - δ) hps).1
    have hα_ds : HasDerivAt (fun s' ↦ α (s', t₁ - δ)) (αs (s, t₁ - δ)) s :=
      (contDiffAt_prod_partials (hα_sm.contDiffAt (isOpen_ball.mem_nhds hps))).1
    have hq_d := W.hasFDerivAt_quad hy_c hαs_c
    exact hq_d.comp_hasDerivAt s hα_ds
  have hf0 : f 0 = 0 := by
    have hrev := W.radialGeoVel_reverse hx_c hy_c (hrev_ball _ hx_sym _ hy_sym)
    dsimp only [f]
    rw [← hrev.2]
    dsimp only [WhiteheadNbhd.quad, x_of, y_of] at hlog_δ ⊢
    rw [hlog_δ, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
      (hα_ball_props (0, t₁ - δ) hp_minus).2.2.1, mul_zero, mul_zero]
  have hf'0 : f' 0 = 0 := by
    dsimp only [f']
    rw [show α (0, t₁ - δ) = x_of δ from rfl, hΨ_δ, map_smul, smul_apply, smul_eq_mul,
      S.metricInCoord_symm q (x_of δ) (T_of δ) (J_of δ),
      (hα_ball_props (0, t₁ - δ) hp_minus).2.2.2 ht_minus_Icc, mul_zero, mul_zero]
  have hf''_0 : HasDerivAt f' (Q2 δ) (0 : ℝ) := by
    have hα_at_m := hα_sm.contDiffAt (isOpen_ball.mem_nhds hp_minus)
    obtain ⟨hα_ds, _, hαs_dt, hαt_ds, hαs_ds⟩ := contDiffAt_prod_partials hα_at_m
    have hΨ_ds : HasDerivAt (fun s ↦ Ψ (y_of δ, α (s, t₁ - δ)))
        ((fderiv ℝ Ψ (y_of δ, x_of δ)) (0, J_of δ)) (0 : ℝ) := by
      have hd := (hΨ_contDiffAt hy_sym hx_sym).differentiableAt (by simp)
      change HasDerivAt (Ψ ∘ fun s ↦ (y_of δ, α (s, t₁ - δ)))
        ((fderiv ℝ Ψ (y_of δ, x_of δ)) (0, J_of δ)) (0 : ℝ)
      exact hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_prodMk (hasDerivAt_const (0 : ℝ) (y_of δ)) hα_ds)
    have h1 := (hasDerivAt_metricInCoord (S := S) (q := q) (W.coordSet_subset_target hx_c) rfl
      hα_ds hΨ_ds hαs_ds).const_mul 2
    have hH_ds := hasDerivAt_metricInCoord (S := S) (q := q) (W.coordSet_subset_target hx_c) rfl
      hα_ds hαs_ds hαt_ds
    have hH_ev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ S.metricInCoord q (α (s, t₁ - δ)) (αs (s, t₁ - δ)) (αt (s, t₁ - δ)) := by
      obtain ⟨ρs, hρs, hρs_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (0, t₁ - δ) hp_minus
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρs)] with s hs
      have hps : (s, t₁ - δ) ∈ ball ((0 : ℝ), t₁) r_loc := hρs_sub (by
        rw [mem_ball, Prod.dist_eq, max_lt_iff];
        exact ⟨by simpa [mem_ball] using hs, by simpa using hρs⟩)
      exact ((hα_ball_props (s, t₁ - δ) hps).2.2.2 ht_minus_Icc).symm
    have hH0_eq := (hH_ds.congr_of_eventuallyEq hH_ev).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hdt_eq : deriv (fun t ↦
      αs (0, t)) (t₁ - δ) = fderiv ℝ (fderiv ℝ α) (0, t₁ - δ) (0, 1) (1, 0) :=
      hαs_dt.deriv
    refine h1.congr_deriv ?_
    change 2 * (S.metricInCoord q (x_of δ)
        ((fderiv ℝ Ψ (y_of δ, x_of δ)) (0,
          J_of δ) + S.christoffel q (x_of δ) (J_of δ) (Ψ (y_of δ, x_of δ)))
        (J_of δ) +
      S.metricInCoord q (x_of δ) (Ψ (y_of δ, x_of δ))
        (fderiv ℝ (fderiv ℝ α) (0, t₁ - δ) (1, 0) (1,
          0) + S.christoffel q (x_of δ) (J_of δ) (J_of δ))) = Q2 δ
    dsimp only [Q2, DJ_of]
    rw [hdt_eq, hΨ_δ]
    have hsm_term : S.metricInCoord q (x_of δ) (-(2 * δ) • T_of δ)
        (fderiv ℝ (fderiv ℝ α) (0, t₁ - δ) (1, 0) (1,
          0) + S.christoffel q (x_of δ) (J_of δ) (J_of δ)) =
        -(2 * δ) * S.metricInCoord q (x_of δ)
          (fderiv ℝ (fderiv ℝ α) (0, t₁ - δ) (1, 0) (1,
            0) + S.christoffel q (x_of δ) (J_of δ) (J_of δ)) (T_of δ) := by
      rw [map_smul, smul_apply, smul_eq_mul, S.metricInCoord_symm]
    change 2 * (S.metricInCoord q (x_of δ)
        ((fderiv ℝ Ψ (y_of δ, x_of δ)) (0,
          J_of δ) + S.christoffel q (x_of δ) (J_of δ) (-(2 * δ) • T_of δ))
        (J_of δ) +
      S.metricInCoord q (x_of δ) (-(2 * δ) • T_of δ)
        (fderiv ℝ (fderiv ℝ α) (0, t₁ - δ) (1, 0) (1,
          0) + S.christoffel q (x_of δ) (J_of δ) (J_of δ))) = _
    rw [hsm_term]
    rw [S.christoffel_symm (J_of δ) (T_of δ), S.metricInCoord_symm q (x_of δ) (J_of δ)
      (fderiv ℝ (fderiv ℝ α) (0, t₁ - δ) (0, 1) (1,
        0) + S.christoffel q (x_of δ) (T_of δ) (J_of δ))] at hH0_eq
    change S.metricInCoord q (x_of δ)
        (fderiv ℝ (fderiv ℝ α) (0, t₁ - δ) (1, 0) (1,
          0) + S.christoffel q (x_of δ) (J_of δ) (J_of δ)) (T_of δ) +
      S.metricInCoord q (x_of δ)
        (fderiv ℝ (fderiv ℝ α) (0, t₁ - δ) (0, 1) (1,
          0) + S.christoffel q (x_of δ) (T_of δ) (J_of δ)) (J_of δ) =
      0 at hH0_eq
    linear_combination -4 * δ * hH0_eq
  -- Step 7: By `eventually_neg_of_hasDerivAt_zero_neg`, for small `s > 0`, `f s < 0`,
  -- `W.IsCoordFutureTimelike (α (s, t₁ - δ)) (W.log (α (s, t₁ - δ)) (y_of δ))`, hence
  -- `ι (c s) ≪ (u b).proj`.
  have hf_neg_ev := eventually_neg_of_hasDerivAt_zero_neg hf0 hf'0 hQ2_lt hf_deriv hf''_0
  have hps_ev : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), (s, t₁ - δ) ∈ ball ((0 : ℝ), t₁) r_loc := by
    obtain ⟨ρs, hρs, hρs_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (0, t₁ - δ) hp_minus
    exact (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρs)) fun s hs ↦
      hρs_sub (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff];
      exact ⟨by simpa [mem_ball] using hs, by simpa using hρs⟩)).filter_mono
      nhdsWithin_le_nhds
  -- Future-directedness of `W.log (x_of δ) (y_of δ) = (2 * δ) • T_of δ` gives `G(x_of δ)(log, T) <
  -- 0`.
  have hT_neg0 : S.metricInCoord q (x_of δ) (W.log (x_of δ) (y_of δ))
      (e.continuousLinearMapAt ℝ (φ.symm (x_of δ)) (S.timeOrientation (φ.symm (x_of δ)))) < 0 := by
    rw [hlog_δ, map_smul, smul_apply, smul_eq_mul, S.metricInCoord_apply]
    have hsrc_m : γ (0, t₁ - δ) ∈ (chartAt H q).source := (hr_loc_sub hp_minus).2.1
    have hbase_m : γ (0, t₁ - δ) ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc_m
    have hx_inv : φ.symm (x_of δ) = (S.maxGeo (v₀ 0) (t₁ - δ)).proj :=
      φ.left_inv (by simpa [φ, extChartAt_source] using hsrc_m)
    have hsym_T : e.symmL ℝ (φ.symm (x_of δ)) (e.continuousLinearMapAt ℝ (φ.symm (x_of δ))
        (S.timeOrientation (φ.symm (x_of δ)))) =
          S.timeOrientation (S.maxGeo (v₀ 0) (t₁ - δ)).proj := by
      rw [hx_inv, Trivialization.symmL_apply e hbase_m,
        e.continuousLinearMapAt_apply_of_mem ℝ hbase_m,
        e.symm_apply_apply_mk hbase_m]
    have hsym_v : e.symmL ℝ (φ.symm (x_of δ)) (T_of δ) = (S.maxGeo (v₀ 0) (t₁ - δ)).snd := by
      rw [hx_inv]; dsimp only [T_of]
      rw [(hα_ball_props (0, t₁ - δ) hp_minus).2.1, Trivialization.symmL_apply e hbase_m,
        e.continuousLinearMapAt_apply_of_mem ℝ hbase_m, e.symm_apply_apply_mk hbase_m]
    rw [hsym_v, hsym_T, hx_inv]
    have hnull_m : S.IsFutureNull (S.maxGeo (v₀ 0) (t₁ - δ)).proj (S.maxGeo (v₀ 0) (t₁ - δ)).snd :=
      by
      have h0n : S.IsFutureNull (S.maxGeo (v₀ 0) 0).proj (S.maxGeo (v₀ 0) 0).snd := by
        have aux : ∀ {a₁ a₂ : TangentBundle I M}, a₁ = a₂ → S.IsFutureNull a₂.proj a₂.snd →
            S.IsFutureNull a₁.proj a₁.snd := by rintro _ _ rfl h; exact h
        exact aux (S.maxGeo_zero (v₀ 0)) (hv₀_null 0 ⟨by linarith, hε⟩)
      exact S.isFutureNull_of_isGeodesicVelocityCurveOn hb
        ((S.isGeodesicVelocityCurveOn_maxGeo (v₀ 0)).mono (hv₀_dom 0 ⟨by linarith, hε⟩))
        h0n ht_minus_Icc
    exact mul_neg_of_pos_of_neg (by linarith [hδ_pos]) hnull_m.2
  have hT_ev : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] (0 : ℝ), S.metricInCoord q (α (s, t₁ - δ))
      (W.log (α (s, t₁ - δ)) (y_of δ))
      (e.continuousLinearMapAt ℝ (φ.symm (α (s,
        t₁ - δ))) (S.timeOrientation (φ.symm (α (s, t₁ - δ))))) < 0 := by
    have hα_c : ContinuousAt (fun s ↦ α (s, t₁ - δ)) 0 :=
      ContinuousAt.comp (g := α) (f := fun s : ℝ ↦ (s, t₁ - δ))
        (hα_sm.contDiffAt (isOpen_ball.mem_nhds hp_minus)).continuousAt
        (continuous_id.continuousAt.prodMk continuous_const.continuousAt)
    have hlog_c : ContinuousAt (fun s ↦ W.log (α (s, t₁ - δ)) (y_of δ)) 0 :=
      ContinuousAt.comp (g := fun z ↦ W.log z (y_of δ)) (f := fun s ↦ α (s, t₁ - δ))
        ((W.log_contDiff.comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun z hz ↦ ⟨hz, hy_c⟩)).contDiffAt (W.isOpen_coordSet.mem_nhds hx_c)).continuousAt hα_c
    have hTfn_c : ContinuousAt (fun s ↦ e.continuousLinearMapAt ℝ (φ.symm (α (s, t₁ - δ)))
        (S.timeOrientation (φ.symm (α (s, t₁ - δ))))) 0 := by
      have hsec_c : Continuous (fun p : M ↦ (⟨p, S.timeOrientation p⟩ : TangentBundle I M)) :=
        S.timeOrientation_contMDiff.continuous
      have hsrc_m : γ (0, t₁ - δ) ∈ (chartAt H q).source := (hr_loc_sub hp_minus).2.1
      have hbase_m : φ.symm (x_of δ) ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using
          φ.map_target (W.coordSet_subset_target hx_c)
      have h1 : ContinuousAt (fun z : E ↦
        (e ⟨φ.symm z, S.timeOrientation (φ.symm z)⟩).2) (x_of δ) :=
        (continuous_snd.continuousAt.comp
          ((e.continuousOn.continuousAt (e.open_source.mem_nhds (by rwa [e.source_eq]))).comp
            hsec_c.continuousAt)).comp
          ((continuousOn_extChartAt_symm q).continuousAt
            ((isOpen_extChartAt_target q).mem_nhds (W.coordSet_subset_target hx_c)))
      have h2 : ContinuousAt (fun z : E ↦
        e.continuousLinearMapAt ℝ (φ.symm z) (S.timeOrientation (φ.symm z)))
          (x_of δ) :=
        h1.congr
          (Filter.eventually_of_mem
          ((isOpen_extChartAt_target q).mem_nhds (W.coordSet_subset_target hx_c))
          fun z hz ↦ by
            have hzb : φ.symm z ∈ e.baseSet := by
              simpa [e, TangentBundle.trivializationAt_baseSet, φ,
                extChartAt_source] using φ.map_target hz
            exact (e.continuousLinearMapAt_apply_of_mem ℝ hzb _).symm)
      exact ContinuousAt.comp (g :=
        fun z : E ↦ e.continuousLinearMapAt ℝ (φ.symm z) (S.timeOrientation (φ.symm z)))
        (f := fun s ↦ α (s, t₁ - δ)) h2 hα_c
    let bas := Module.finBasis ℝ E
    have hcont_all : ContinuousAt (fun s ↦ S.metricInCoord q (α (s, t₁ - δ))
        (W.log (α (s, t₁ - δ)) (y_of δ))
        (e.continuousLinearMapAt ℝ (φ.symm (α (s,
          t₁ - δ))) (S.timeOrientation (φ.symm (α (s, t₁ - δ)))))) 0 := by
      have hexp (z a b' : E) : S.metricInCoord q z a b' =
          ∑ i, ∑ j, (bas.repr a i * bas.repr b' j) * S.metricInCoord q z (bas i) (bas j) := by
        conv_lhs => rw [← bas.sum_repr a, ← bas.sum_repr b']
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hEq : (fun s ↦ S.metricInCoord q (α (s, t₁ - δ))
          (W.log (α (s, t₁ - δ)) (y_of δ))
          (e.continuousLinearMapAt ℝ (φ.symm (α (s,
            t₁ - δ))) (S.timeOrientation (φ.symm (α (s, t₁ - δ)))))) =
          fun s ↦ ∑ i, ∑ j, (bas.repr (W.log (α (s, t₁ - δ)) (y_of δ)) i *
            bas.repr (e.continuousLinearMapAt ℝ (φ.symm (α (s,
              t₁ - δ))) (S.timeOrientation (φ.symm (α (s, t₁ - δ))))) j) *
            S.metricInCoord q (α (s, t₁ - δ)) (bas i) (bas j) := funext fun s ↦ hexp _ _ _
      rw [ContinuousAt, hEq, hexp]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      have h1 :=
        ((LinearMap.toContinuousLinearMap (bas.coord i)).continuous.continuousAt).comp hlog_c
      have h2 :=
        ((LinearMap.toContinuousLinearMap (bas.coord j)).continuous.continuousAt).comp hTfn_c
      have h3 : ContinuousAt (fun s ↦ S.metricInCoord q (α (s, t₁ - δ)) (bas i) (bas j)) 0 :=
        ContinuousAt.comp (g := fun z ↦ S.metricInCoord q z (bas i) (bas j)) (f :=
          fun s ↦ α (s, t₁ - δ))
          ((((((S.contDiffOn_metricInCoord q).clm_apply (contDiffOn_const (c := bas i))).clm_apply
            (contDiffOn_const (c := bas j))).continuousOn).continuousAt
            ((isOpen_extChartAt_target q).mem_nhds (W.coordSet_subset_target hx_c)))) hα_c
      exact (h1.tendsto.mul h2.tendsto).mul h3.tendsto
    exact (hcont_all.eventually (gt_mem_nhds hT_neg0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs_neg, hps_ball, hs_T⟩ := (hf_neg_ev.and (hps_ev.and hT_ev)).exists
  have hs_sym := (hα_ball_props (s, t₁ - δ) hps_ball).1
  have hrev_s := W.radialGeoVel_reverse (hr_sym_sub hs_sym) hy_c (hrev_ball _ hs_sym _ hy_sym)
  have htl_s : W.IsCoordFutureTimelike (α (s, t₁ - δ)) (W.log (α (s, t₁ - δ)) (y_of δ)) :=
    ⟨by change W.quad (α (s, t₁ - δ)) (y_of δ) < 0; rw [hrev_s.2]; exact hs_neg, hs_T⟩
  have hprec_mid := W.chronologicallyPrecedes_of_log_futureTimelike (hr_sym_sub hs_sym) hy_c htl_s
  have hs_inv : φ.symm (α (s, t₁ - δ)) = (S.maxGeo (v₀ s) (t₁ - δ)).proj :=
    φ.left_inv (by simpa [φ, extChartAt_source] using (hr_loc_sub hps_ball).2.1)
  have hy_inv : φ.symm (y_of δ) = (u (t₁ + δ)).proj := by
    have h1 : φ.symm (y_of δ) = (S.maxGeo (v₀ 0) (t₁ + δ)).proj :=
      φ.left_inv (by simpa [φ, extChartAt_source] using (hr_loc_sub hp_plus).2.1)
    rw [h1, hmax_eq_u (t₁ + δ) ht_plus_Icc]
  rw [hs_inv, hy_inv] at hprec_mid
  -- Push BACK along `S.maxGeo (v₀ s)` on `[0, t₁ - δ]` to `ι (c s)`, and FORWARD along `u` on `[t₁
  -- + δ, b]` to `(u b).proj`.
  have hs_in : s ∈ Ioo (-ε) ε := (hε₀_sub s (hr_loc_sub hps_ball).1.1).2
  have h0s_null : S.IsFutureNull (S.maxGeo (v₀ s) 0).proj (S.maxGeo (v₀ s) 0).snd := by
    have aux : ∀ {a₁ a₂ : TangentBundle I M}, a₁ = a₂ → S.IsFutureNull a₂.proj a₂.snd →
        S.IsFutureNull a₁.proj a₁.snd := by rintro _ _ rfl h; exact h
    exact aux (S.maxGeo_zero (v₀ s)) (hv₀_null s hs_in)
  have hprec_back := pushBack_along_futureNullGeodesic ht_minus_Icc.1
    ((S.isGeodesicVelocityCurveOn_maxGeo (v₀ s)).mono
      ((Icc_subset_Icc_right ht_minus_Icc.2).trans (hv₀_dom s hs_in)))
    h0s_null hprec_mid
  rw [S.maxGeo_zero, hv₀_proj s hs_in] at hprec_back
  have hu_plus_null : S.IsFutureNull (u (t₁ + δ)).proj (u (t₁ + δ)).snd := by
    have h0n : S.IsFutureNull (u 0).proj (u 0).snd := by
      have aux : ∀ {a₁ a₂ : TangentBundle I M}, a₁ = a₂ → S.IsFutureNull a₁.proj a₁.snd →
          S.IsFutureNull a₂.proj a₂.snd := by rintro _ _ rfl h; exact h
      exact aux hv₀_0 (hv₀_null 0 ⟨by linarith, hε⟩)
    exact S.isFutureNull_of_isGeodesicVelocityCurveOn hb hgeo h0n ht_plus_Icc
  have hprec_final := pushUp_along_futureNullGeodesic ht_plus_Icc.2
    (hgeo.mono (Icc_subset_Icc_left ht_plus_Icc.1)) hu_plus_null hprec_back
  exact ⟨ι (c s), ⟨c s, rfl⟩, hprec_final⟩

end Spacetime

end Lorentzian
