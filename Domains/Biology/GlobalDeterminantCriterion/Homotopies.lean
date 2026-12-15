/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.GlobalDeterminantCriterion.Counting
public import MathlibExt.Analysis.InnerProductSpace.ConvexProjection

/-!
# The flow homotopy

For a semiflow on a closed convex set `P ⊆ ℝˢ` with generator `F`, let `r` be the nearest-point
retraction onto `P`. The maps `v ↦ (v - r v) + τ⁻¹ (r v - Φ_τ (r v))` deform
`v ↦ (v - r v) - F (r v)` into maps built from the time-`T` flow. Their zeros are fixed points of
the flow, or equilibria at `τ = 0`. Further deformations end at `v ↦ v - p`.

## References

* [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
  multistationarity* (Supporting Information, §3.3, proof of Theorem
  3)][conradi2017multistationarity], which compares
  the vector field with the time-`T` map `x ↦ (φ(x, T) - x) / T`; the deformation here follows
  the same idea.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MathlibExt.Analysis.InnerProductSpace.ConvexProjection LocalDegree

namespace SemiflowHomotopy

variable {s : ℕ}

/-- A semiflow `Φ` on a closed convex set `P ⊆ ℝˢ` with generator `F`. -/
structure FlowData (s : ℕ) where
  /-- The invariant closed convex set. -/
  P : Set (EuclideanSpace ℝ (Fin s))
  /-- The semiflow. -/
  Φ : ℝ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)
  /-- The generator. -/
  F : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)
  isClosed_P : IsClosed P
  convex_P : Convex ℝ P
  nonempty_P : P.Nonempty
  continuous_F : Continuous F
  continuousOn_Φ : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin s) => Φ q.1 q.2) (Ici 0 ×ˢ P)
  mapsTo_Φ : ∀ t, 0 ≤ t → ∀ v ∈ P, Φ t v ∈ P
  small : ∀ C, IsCompact C → C ⊆ P → ∀ ε > 0, ∃ τ₀ > 0, ∀ τ ∈ Ioc 0 τ₀, ∀ q ∈ C,
    ‖Φ τ q - q - τ • F q‖ ≤ ε * τ
  tangent : ∀ q ∈ P, ∀ ν, (∀ w ∈ P, inner ℝ ν (w - q) ≤ 0) → inner ℝ ν (F q) ≤ 0

namespace FlowData

variable (D : FlowData s)

/-- The nearest-point retraction onto `P`. -/
def r (v : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) := convexProjection D.P v

theorem isComplete_P : IsComplete D.P := D.isClosed_P.isComplete

theorem r_mem (v : EuclideanSpace ℝ (Fin s)) : D.r v ∈ D.P :=
  convexProjection_mem D.nonempty_P D.isComplete_P D.convex_P v

theorem r_variational (v : EuclideanSpace ℝ (Fin s)) :
    ∀ w ∈ D.P, inner ℝ (v - D.r v) (w - D.r v) ≤ 0 :=
  convexProjection_variational D.nonempty_P D.isComplete_P D.convex_P v

theorem r_eq_self {v : EuclideanSpace ℝ (Fin s)} (hv : v ∈ D.P) : D.r v = v :=
  convexProjection_eq_self_of_mem D.nonempty_P D.isComplete_P D.convex_P hv

theorem continuous_r : Continuous D.r :=
  (lipschitzWith_convexProjection D.nonempty_P D.isComplete_P D.convex_P).continuous

/-- If `v - r v` is a nonnegative multiple of `w - r v` for some `w ∈ P`, then `v ∈ P`. -/
theorem eq_r_of_sub_eq_smul {v w : EuclideanSpace ℝ (Fin s)} (hw : w ∈ D.P) {a : ℝ}
    (ha : 0 < a) (h : v - D.r v = a • (w - D.r v)) : v = D.r v := by
  have h1 := D.r_variational v w hw
  have h2 : w - D.r v = a⁻¹ • (v - D.r v) := by
    rw [h, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  rw [h2, inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h3 : ‖v - D.r v‖ ^ 2 ≤ 0 := by
    rw [← mul_zero a⁻¹] at h1
    exact le_of_mul_le_mul_left h1 (inv_pos.2 ha)
  have : ‖v - D.r v‖ = 0 := by nlinarith [norm_nonneg (v - D.r v)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- The map `G₀ v = (v - r v) - F (r v)`. -/
def G0 (v : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) := (v - D.r v) - D.F (D.r v)

/-- **Zeros of `G₀` are the equilibria in `P`.** -/
theorem G0_eq_zero {v : EuclideanSpace ℝ (Fin s)} (h : D.G0 v = 0) : v ∈ D.P ∧ D.F v = 0 := by
  have h1 : v - D.r v = D.F (D.r v) := sub_eq_zero.1 h
  have h2 := D.tangent (D.r v) (D.r_mem v) (v - D.r v) (D.r_variational v)
  rw [h1, real_inner_self_eq_norm_sq] at h2
  have h3 : D.F (D.r v) = 0 := by
    have : ‖D.F (D.r v)‖ = 0 := by nlinarith [norm_nonneg (D.F (D.r v))]
    exact norm_eq_zero.1 this
  have hv : v = D.r v := sub_eq_zero.1 (h1.trans h3)
  refine ⟨hv ▸ D.r_mem v, ?_⟩
  rw [hv]; exact h3

/-- The map `J_τ v = (v - r v) + τ⁻¹ (r v - Φ_τ (r v))`. -/
def Jt (τ : ℝ) (v : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  (v - D.r v) + τ⁻¹ • (D.r v - D.Φ τ (D.r v))

/-- **Zeros of `J_τ` are fixed points of `Φ_τ`.** -/
theorem Jt_eq_zero {τ : ℝ} (hτ : 0 < τ) {v : EuclideanSpace ℝ (Fin s)} (h : D.Jt τ v = 0) :
    v ∈ D.P ∧ D.Φ τ v = v := by
  have h1 : v - D.r v = τ⁻¹ • (D.Φ τ (D.r v) - D.r v) := by
    rw [← neg_sub (D.r v) (D.Φ τ (D.r v)), smul_neg, eq_neg_iff_add_eq_zero]; exact h
  have hv := D.eq_r_of_sub_eq_smul (D.mapsTo_Φ τ hτ.le _ (D.r_mem v)) (inv_pos.2 hτ) h1
  refine ⟨hv ▸ D.r_mem v, ?_⟩
  rw [← hv, sub_self] at h1
  have := (smul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero hτ.ne')
  exact sub_eq_zero.1 this

/-- The map `J'_λ v = (v - r v) + T⁻¹ (r v - (λ Φ_T (r v) + (1 - λ) p))`. -/
def Jl (T : ℝ) (p : EuclideanSpace ℝ (Fin s)) (l : ℝ) (v : EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin s) :=
  (v - D.r v) + T⁻¹ • (D.r v - (l • D.Φ T (D.r v) + (1 - l) • p))

/-- **Zeros of `J'_λ`.** -/
theorem Jl_eq_zero {T : ℝ} (hT : 0 < T) {p : EuclideanSpace ℝ (Fin s)} (hp : p ∈ D.P) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {v : EuclideanSpace ℝ (Fin s)} (h : D.Jl T p l v = 0) :
    v ∈ D.P ∧ v = l • D.Φ T v + (1 - l) • p := by
  have hw : l • D.Φ T (D.r v) + (1 - l) • p ∈ D.P :=
    D.convex_P (D.mapsTo_Φ T hT.le _ (D.r_mem v)) hp hl0 (by linarith) (by ring)
  have h1 : v - D.r v = T⁻¹ • ((l • D.Φ T (D.r v) + (1 - l) • p) - D.r v) := by
    rw [← neg_sub (D.r v) (l • D.Φ T (D.r v) + (1 - l) • p), smul_neg,
      eq_neg_iff_add_eq_zero]; exact h
  have hv := D.eq_r_of_sub_eq_smul hw (inv_pos.2 hT) h1
  refine ⟨hv ▸ D.r_mem v, ?_⟩
  rw [← hv, sub_self] at h1
  have := (smul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero hT.ne')
  exact (sub_eq_zero.1 this).symm

/-- The map `K_κ v = (v - r v) + κ⁻¹ (r v - p)`. -/
def Kk (p : EuclideanSpace ℝ (Fin s)) (κ : ℝ) (v : EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin s) :=
  (v - D.r v) + κ⁻¹ • (D.r v - p)

/-- **The only zero of `K_κ` is `p`.** -/
theorem Kk_eq_zero {p : EuclideanSpace ℝ (Fin s)} (hp : p ∈ D.P) {κ : ℝ} (hκ : 0 < κ)
    {v : EuclideanSpace ℝ (Fin s)} (h : D.Kk p κ v = 0) : v = p := by
  have h1 : v - D.r v = κ⁻¹ • (p - D.r v) := by
    rw [← neg_sub (D.r v) p, smul_neg, eq_neg_iff_add_eq_zero]; exact h
  have hv := D.eq_r_of_sub_eq_smul hp (inv_pos.2 hκ) h1
  rw [← hv, sub_self] at h1
  have := (smul_eq_zero.1 h1.symm).resolve_left (inv_ne_zero hκ.ne')
  exact (sub_eq_zero.1 this).symm

end FlowData

/-! ### The radial retraction onto a ball -/

/-- The radial retraction of `ℝˢ` onto `closedBall p R`. -/
def ballRet (p : EuclideanSpace ℝ (Fin s)) (R : ℝ) (v : EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ (Fin s) :=
  p + shrink R (v - p)

theorem continuous_ballRet (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 < R) :
    Continuous (ballRet p R) :=
  continuous_const.add ((continuous_shrink hR).comp (continuous_id.sub continuous_const))

theorem ballRet_mem (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 < R)
    (v : EuclideanSpace ℝ (Fin s)) : ballRet p R v ∈ closedBall p R := by
  rw [mem_closedBall, dist_eq_norm, ballRet, add_sub_cancel_left]
  exact norm_shrink_le hR _

theorem ballRet_eq_self {p v : EuclideanSpace ℝ (Fin s)} {R : ℝ} (hR : 0 < R)
    (hv : v ∈ closedBall p R) : ballRet p R v = v := by
  rw [ballRet, shrink_of_norm_le hR (by rwa [← dist_eq_norm]), add_sub_cancel]

theorem dist_ballRet_of_not_mem {p v : EuclideanSpace ℝ (Fin s)} {R : ℝ} (hR : 0 < R)
    (hv : v ∉ closedBall p R) : dist (ballRet p R v) p = R := by
  rw [mem_closedBall, not_le, dist_eq_norm] at hv
  rw [dist_eq_norm, ballRet, add_sub_cancel_left, shrink, max_eq_right hv.le, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos hR (lt_trans hR hv))]
  exact div_mul_cancel₀ R (lt_trans hR hv).ne'

/-- A point outside the closed ball is moved by `ballRet` along the ray from `p`. -/
theorem ballRet_sub_of_not_mem {p v : EuclideanSpace ℝ (Fin s)} {R : ℝ}
    (hv : v ∉ closedBall p R) : ballRet p R v - p = (R / ‖v - p‖) • (v - p) := by
  rw [mem_closedBall, not_le, dist_eq_norm] at hv
  rw [ballRet, add_sub_cancel_left, shrink, max_eq_right hv.le]

namespace FlowData

variable (D : FlowData s)

/-- The first homotopy: `(t, v) ↦ J_{T t} (ballRet v)`, with `J_0 = G₀`. -/
def H1 (T : ℝ) (p : EuclideanSpace ℝ (Fin s)) (R : ℝ)
    (q : unitInterval × EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  if T * (q.1 : ℝ) = 0 then D.G0 (ballRet p R q.2) else D.Jt (T * q.1) (ballRet p R q.2)

theorem continuous_G0 : Continuous D.G0 := by
  unfold G0
  exact (continuous_id.sub D.continuous_r).sub (D.continuous_F.comp D.continuous_r)

theorem continuous_H1 {T : ℝ} (hT : 0 < T) (p : EuclideanSpace ℝ (Fin s)) {R : ℝ}
    (hR : 0 < R) : Continuous (D.H1 T p R) := by
  have hbr := continuous_ballRet p hR
  have hg : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
      D.G0 (ballRet p R q.2) := D.continuous_G0.comp (hbr.comp continuous_snd)
  set C := D.r '' closedBall p R with hCdef
  have hC : IsCompact C := (isCompact_closedBall p R).image D.continuous_r
  have hCP : C ⊆ D.P := by rintro _ ⟨v, -, rfl⟩; exact D.r_mem v
  have hmemC : ∀ v, D.r (ballRet p R v) ∈ C := fun v => ⟨_, ballRet_mem p hR v, rfl⟩
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  by_cases ht₀ : T * (q₀.1 : ℝ) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨τ₀, hτ₀, hsm⟩ := D.small C hC hCP (ε / 2) (by positivity)
    obtain ⟨η₁, hη₁, h₁⟩ := Metric.continuousAt_iff.1 hg.continuousAt (ε / 2) (by positivity)
    refine ⟨min η₁ (τ₀ / T), by positivity, fun q hq => ?_⟩
    have hq₁ : dist q q₀ < η₁ := lt_of_lt_of_le hq (min_le_left _ _)
    have hq₂ : dist q q₀ < τ₀ / T := lt_of_lt_of_le hq (min_le_right _ _)
    have hH₀ : D.H1 T p R q₀ = D.G0 (ballRet p R q₀.2) := by simp [H1, ht₀]
    rw [hH₀]
    by_cases ht : T * (q.1 : ℝ) = 0
    · have : D.H1 T p R q = D.G0 (ballRet p R q.2) := by simp [H1, ht]
      rw [this]
      exact lt_trans (h₁ hq₁) (by linarith)
    · have hH : D.H1 T p R q = D.Jt (T * q.1) (ballRet p R q.2) := by simp [H1, ht]
      rw [hH]
      set τ : ℝ := T * (q.1 : ℝ)
      set u := D.r (ballRet p R q.2)
      have hτ0 : 0 < τ := lt_of_le_of_ne (mul_nonneg hT.le q.1.2.1) (Ne.symm ht)
      have hq0 : (q₀.1 : ℝ) = 0 := (mul_eq_zero.1 ht₀).resolve_left hT.ne'
      have hττ₀ : τ ≤ τ₀ := by
        have hdq : dist (q.1 : ℝ) (q₀.1 : ℝ) ≤ dist q q₀ := by
          rw [Prod.dist_eq, ← Subtype.dist_eq]; exact le_max_left _ _
        have h1 : dist (q.1 : ℝ) (q₀.1 : ℝ) < τ₀ / T := lt_of_le_of_lt hdq hq₂
        rw [hq0, Real.dist_eq, sub_zero, abs_of_nonneg q.1.2.1, lt_div_iff₀ hT] at h1
        change T * (q.1 : ℝ) ≤ τ₀
        linarith
      have hest := hsm τ ⟨hτ0, hττ₀⟩ u (hmemC q.2)
      have h3 : ‖D.Jt τ (ballRet p R q.2) - D.G0 (ballRet p R q.2)‖ ≤ ε / 2 := by
        have : D.Jt τ (ballRet p R q.2) - D.G0 (ballRet p R q.2) =
            -(τ⁻¹ • (D.Φ τ u - u - τ • D.F u)) := by
          simp only [Jt, G0, u, smul_sub, smul_smul, inv_mul_cancel₀ hτ0.ne', one_smul]
          abel
        rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hτ0)]
        calc τ⁻¹ * ‖D.Φ τ u - u - τ • D.F u‖ ≤ τ⁻¹ * (ε / 2 * τ) :=
              mul_le_mul_of_nonneg_left hest (inv_nonneg.2 hτ0.le)
          _ = ε / 2 := by field_simp
      calc dist (D.Jt τ (ballRet p R q.2)) (D.G0 (ballRet p R q₀.2))
          ≤ dist (D.Jt τ (ballRet p R q.2)) (D.G0 (ballRet p R q.2)) +
            dist (D.G0 (ballRet p R q.2)) (D.G0 (ballRet p R q₀.2)) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (by rwa [dist_eq_norm]) (h₁ hq₁)
        _ = ε := add_halves ε
  · have hev : D.H1 T p R =ᶠ[𝓝 q₀] fun q => D.Jt (T * q.1) (ballRet p R q.2) := by
      have hc : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) => T * (q.1 : ℝ) :=
        continuous_const.mul (continuous_subtype_val.comp continuous_fst)
      have : ∀ᶠ q in 𝓝 q₀, T * (q.1 : ℝ) ≠ 0 := hc.continuousAt.eventually_ne ht₀
      filter_upwards [this] with q hq
      simp [H1, hq]
    refine ContinuousAt.congr ?_ hev.symm
    have hτpos : 0 < T * (q₀.1 : ℝ) :=
      lt_of_le_of_ne (mul_nonneg hT.le q₀.1.2.1) (Ne.symm ht₀)
    have hτc : ContinuousAt (fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
        T * (q.1 : ℝ)) q₀ := by fun_prop
    have hrc : ContinuousAt (fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
        D.r (ballRet p R q.2)) q₀ := (D.continuous_r.comp (hbr.comp continuous_snd)).continuousAt
    have hΦc : ContinuousAt (fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
        D.Φ (T * q.1) (D.r (ballRet p R q.2))) q₀ := by
      have h1 : ContinuousWithinAt (fun q : ℝ × EuclideanSpace ℝ (Fin s) => D.Φ q.1 q.2)
          (Ici 0 ×ˢ D.P) (T * (q₀.1 : ℝ), D.r (ballRet p R q₀.2)) :=
        D.continuousOn_Φ _ ⟨hτpos.le, D.r_mem _⟩
      have h2 : Tendsto (fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
          (T * (q.1 : ℝ), D.r (ballRet p R q.2))) (𝓝 q₀)
          (𝓝[Ici 0 ×ˢ D.P] (T * (q₀.1 : ℝ), D.r (ballRet p R q₀.2))) :=
        tendsto_nhdsWithin_iff.2 ⟨hτc.prodMk hrc, Eventually.of_forall fun q =>
          ⟨mul_nonneg hT.le q.1.2.1, D.r_mem _⟩⟩
      exact h1.tendsto.comp h2
    unfold Jt
    exact ((hbr.comp continuous_snd).continuousAt.sub hrc).add
      ((hτc.inv₀ hτpos.ne').smul (hrc.sub hΦc))

end FlowData

namespace FlowData

variable (D : FlowData s)

theorem continuous_Φ_r {T : ℝ} (hT : 0 ≤ T) : Continuous fun v => D.Φ T (D.r v) := by
  have h1 : ContinuousOn (fun v => D.Φ T v) D.P :=
    D.continuousOn_Φ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => ⟨hT, hv⟩)
  exact h1.comp_continuous D.continuous_r D.r_mem

theorem continuous_Jt {T : ℝ} (hT : 0 ≤ T) : Continuous (D.Jt T) := by
  have h1 := D.continuous_Φ_r hT
  have h2 := D.continuous_r
  unfold Jt
  fun_prop

theorem continuous_Kk (p : EuclideanSpace ℝ (Fin s)) (κ : ℝ) : Continuous (D.Kk p κ) := by
  have h2 := D.continuous_r
  unfold Kk
  fun_prop

theorem continuous_Jl {T : ℝ} (hT : 0 < T) (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 < R) :
    Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
      D.Jl T p q.1 (ballRet p R q.2) := by
  have hbr := continuous_ballRet p hR
  have hrc : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
      D.r (ballRet p R q.2) := D.continuous_r.comp (hbr.comp continuous_snd)
  have hΦc : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
      D.Φ T (D.r (ballRet p R q.2)) := (D.continuous_Φ_r hT.le).comp (hbr.comp continuous_snd)
  have hbc : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) => ballRet p R q.2 :=
    hbr.comp continuous_snd
  unfold Jl
  fun_prop

theorem continuous_Kk_comp (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 < R)
    {κ : unitInterval → ℝ} (hκ : Continuous κ) (hκ0 : ∀ t, κ t ≠ 0) :
    Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
      D.Kk p (κ q.1) (ballRet p R q.2) := by
  have hbr := continuous_ballRet p hR
  have hrc : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
      D.r (ballRet p R q.2) := D.continuous_r.comp (hbr.comp continuous_snd)
  have hbc : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) => ballRet p R q.2 :=
    hbr.comp continuous_snd
  have hκc : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) => (κ q.1)⁻¹ :=
    (hκ.comp continuous_fst).inv₀ fun q => hκ0 q.1
  unfold Kk
  fun_prop

theorem kappa_pos {T t : ℝ} (hT : 0 < T) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < (1 - t) * T + t := by
  rcases eq_or_lt_of_le h0 with rfl | ht
  · simpa using hT
  · have := mul_nonneg (sub_nonneg.2 h1) hT.le; linarith

/-- `G₀ ∘ ballRet` as a continuous map. -/
def J0map (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 < R) :
    C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)) :=
  ⟨fun v => D.G0 (ballRet p R v), D.continuous_G0.comp (continuous_ballRet p hR)⟩

/-- `J_T ∘ ballRet` as a continuous map. -/
def J1map {T : ℝ} (hT : 0 < T) (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 < R) :
    C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)) :=
  ⟨fun v => D.Jt T (ballRet p R v), (D.continuous_Jt hT.le).comp (continuous_ballRet p hR)⟩

/-- `K_T ∘ ballRet` as a continuous map. -/
def J2map (T : ℝ) (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 < R) :
    C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)) :=
  ⟨fun v => D.Kk p T (ballRet p R v), (D.continuous_Kk p T).comp (continuous_ballRet p hR)⟩

/-- `ballRet - p` as a continuous map. -/
def J3map (p : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 < R) :
    C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)) :=
  ⟨fun v => ballRet p R v - p, (continuous_ballRet p hR).sub continuous_const⟩

/-- **The flow homotopy ends at the translation.** Suppose the equilibria and the fixed points of
the time-`τ` maps lie in a set `K ⊆ B(p, R)`, and the time-`T` map carries the points of `P` on the
sphere `S(p, R)` into `B(p, R)`. Then `G₀ ∘ ballRet` and `v ↦ v - p` induce the same map
`H_s(ℝˢ, ℝˢ ∖ closedBall p R) → H_s(ℝˢ, ℝˢ ∖ {0})`.

Source: derived here; the use of the time-`T` map follows
[C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
multistationarity* (Supporting Information, §3.3, proof of Theorem
3)][conradi2017multistationarity]. -/
theorem Hs_map_G0_eq {p : EuclideanSpace ℝ (Fin s)} (hp : p ∈ D.P) {R : ℝ} (hR : 0 < R)
    {T : ℝ} (hT : 0 < T) {Kset : Set (EuclideanSpace ℝ (Fin s))} (hKball : Kset ⊆ ball p R)
    (hFK : ∀ u ∈ D.P, D.F u = 0 → u ∈ Kset)
    (hΦK : ∀ u ∈ D.P, ∀ τ, 0 < τ → D.Φ τ u = u → u ∈ Kset)
    (hΦT : ∀ u ∈ D.P, dist u p = R → D.Φ T u ∈ ball p R)
    (hB : MapsTo (D.J0map p hR) (closedBall p R)ᶜ ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ)
    (hτ : MapsTo (translate p) (closedBall p R)ᶜ ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ) :
    (Hs s).map (pairMap _ hB) = (Hs s).map (pairMap (translate p) hτ) := by
  have hbr := continuous_ballRet p hR
  have hsph : ∀ v, v ∉ closedBall p R → dist (ballRet p R v) p = R := fun v hv =>
    dist_ballRet_of_not_mem hR hv
  have hnotK : ∀ v, v ∉ closedBall p R → ballRet p R v ∉ Kset := fun v hv hK => by
    have := hKball hK
    rw [mem_ball, hsph v hv] at this
    exact lt_irrefl _ this
  -- the maps
  set J1 := D.J1map hT p hR
  set J2 := D.J2map T p hR
  set J3 := J3map p hR
  have hJ1 : MapsTo J1 (closedBall p R)ᶜ ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := by
    intro v hv h
    obtain ⟨hu, hfix⟩ := D.Jt_eq_zero hT h
    exact hnotK v hv (hΦK _ hu T hT hfix)
  have hJ2 : MapsTo J2 (closedBall p R)ᶜ ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := by
    intro v hv h
    have := D.Kk_eq_zero hp hT h
    have h2 := hsph v hv
    rw [this, dist_self] at h2
    exact hR.ne' h2.symm
  have hJ3 : MapsTo J3 (closedBall p R)ᶜ ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := by
    intro v hv h
    have h2 := hsph v hv
    rw [dist_eq_norm] at h2
    change ballRet p R v - p = 0 at h
    rw [h, norm_zero] at h2
    exact hR.ne' h2.symm
  -- stage 1: the flow homotopy
  let K1 : ContinuousMap.Homotopy (D.J0map p hR) J1 :=
    { toFun := D.H1 T p R
      continuous_toFun := D.continuous_H1 hT p hR
      map_zero_left := fun v => by simp [H1, J0map]
      map_one_left := fun v => by simp [H1, hT.ne', J1, J1map] }
  have hK1 : ∀ t, MapsTo (fun v => K1 (t, v)) (closedBall p R)ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := by
    intro t v hv h
    change D.H1 T p R (t, v) = 0 at h
    unfold H1 at h
    split_ifs at h with ht
    · obtain ⟨hu, hF⟩ := D.G0_eq_zero h
      exact hnotK v hv (hFK _ hu hF)
    · have hτ0 : 0 < T * (t : ℝ) := lt_of_le_of_ne (mul_nonneg hT.le t.2.1) (Ne.symm ht)
      obtain ⟨hu, hfix⟩ := D.Jt_eq_zero hτ0 h
      exact hnotK v hv (hΦK _ hu _ hτ0 hfix)
  -- stage 2: from the time-`T` map to the point `p`
  let K2 : ContinuousMap.Homotopy J2 J1 :=
    { toFun := fun q => D.Jl T p q.1 (ballRet p R q.2)
      continuous_toFun := D.continuous_Jl hT p hR
      map_zero_left := fun v => by simp [Jl, Kk, J2, J2map]
      map_one_left := fun v => by simp [Jl, Jt, J1, J1map] }
  have hK2 : ∀ t, MapsTo (fun v => K2 (t, v)) (closedBall p R)ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := by
    intro t v hv h
    change D.Jl T p t (ballRet p R v) = 0 at h
    obtain ⟨hu, heq⟩ := D.Jl_eq_zero hT hp t.2.1 t.2.2 h
    have h1 := hsph v hv
    have h2 := hΦT _ hu h1
    rw [mem_ball] at h2
    have h3 : ballRet p R v - p = (t : ℝ) • (D.Φ T (ballRet p R v) - p) := by
      conv_lhs => rw [heq]
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [dist_eq_norm, h3, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1, ← dist_eq_norm]
      at h1
    have : (t : ℝ) * dist (D.Φ T (ballRet p R v)) p < R :=
      lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg t.2.2) h2
    linarith
  -- stage 3: shrinking the time scale to `1`
  let K3 : ContinuousMap.Homotopy J2 J3 :=
    { toFun := fun q => D.Kk p ((1 - (q.1 : ℝ)) * T + q.1) (ballRet p R q.2)
      continuous_toFun := D.continuous_Kk_comp p hR
        (κ := fun t : unitInterval => (1 - (t : ℝ)) * T + t) (by fun_prop)
        (fun t => (kappa_pos hT t.2.1 t.2.2).ne')
      map_zero_left := fun v => by simp [Kk, J2, J2map]
      map_one_left := fun v => by simp [Kk, J3, J3map] }
  have hK3 : ∀ t, MapsTo (fun v => K3 (t, v)) (closedBall p R)ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := by
    intro t v hv h
    change D.Kk p ((1 - (t : ℝ)) * T + t) (ballRet p R v) = 0 at h
    have hκ : 0 < (1 - (t : ℝ)) * T + t := kappa_pos hT t.2.1 t.2.2
    have := D.Kk_eq_zero hp hκ h
    have h2 := hsph v hv
    rw [this, dist_self] at h2
    exact hR.ne' h2.symm
  -- stage 4: undoing the retraction onto the ball
  let K4 : ContinuousMap.Homotopy J3 (translate p) :=
    { toFun := fun q => ((1 - (q.1 : ℝ)) • ballRet p R q.2 + (q.1 : ℝ) • q.2) - p
      continuous_toFun := by
        have hbc : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin s) =>
            ballRet p R q.2 := hbr.comp continuous_snd
        fun_prop
      map_zero_left := fun v => by simp [J3, J3map]
      map_one_left := fun v => by simp }
  have hK4 : ∀ t, MapsTo (fun v => K4 (t, v)) (closedBall p R)ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ := by
    intro t v hv h
    change ((1 - (t : ℝ)) • ballRet p R v + (t : ℝ) • v) - p = 0 at h
    have hvp : v - p ≠ 0 := by
      intro h'; apply hv; rw [sub_eq_zero.1 h']; exact mem_closedBall_self hR.le
    have hn : 0 < ‖v - p‖ := norm_pos_iff.2 hvp
    have h1 : ((1 - (t : ℝ)) • ballRet p R v + (t : ℝ) • v) - p =
        ((1 - (t : ℝ)) * (R / ‖v - p‖) + t) • (v - p) := by
      have := ballRet_sub_of_not_mem hv
      rw [add_smul, mul_smul, ← this]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    rw [h1] at h
    have hc : 0 < (1 - (t : ℝ)) * (R / ‖v - p‖) + t := by
      have h0 := t.2.1; have h1 := t.2.2
      have : 0 < R / ‖v - p‖ := div_pos hR hn
      rcases eq_or_lt_of_le h0 with h' | h'
      · rw [← h']; simp only [sub_zero, one_mul, add_zero]; exact this
      · nlinarith
    exact hvp ((smul_eq_zero.1 h).resolve_left hc.ne')
  calc (Hs s).map (pairMap _ hB) = (Hs s).map (pairMap J1 hJ1) :=
        Hs_map_eq_of_homotopy K1 hK1 hB hJ1
    _ = (Hs s).map (pairMap J2 hJ2) := (Hs_map_eq_of_homotopy K2 hK2 hJ2 hJ1).symm
    _ = (Hs s).map (pairMap J3 hJ3) := Hs_map_eq_of_homotopy K3 hK3 hJ2 hJ3
    _ = (Hs s).map (pairMap (translate p) hτ) := Hs_map_eq_of_homotopy K4 hK4 hJ3 hτ

end FlowData

/-! ### Isolated zeros -/

/-- An injective linear endomorphism of a finite-dimensional space is bounded below. -/
theorem exists_pos_le_norm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hA : Function.Injective A) :
    ∃ c > 0, ∀ w, c * ‖w‖ ≤ ‖A w‖ := by
  let e := (LinearEquiv.ofInjectiveEndo (A : E →ₗ[ℝ] E) hA).toContinuousLinearEquiv
  set M := ‖(e.symm : E →L[ℝ] E)‖
  refine ⟨(M + 1)⁻¹, by positivity, fun w => ?_⟩
  have hew : e w = A w := rfl
  have h1 : ‖w‖ ≤ M * ‖A w‖ := by
    calc ‖w‖ = ‖(e.symm : E →L[ℝ] E) (A w)‖ := by
          rw [← hew]; simp
      _ ≤ M * ‖A w‖ := (e.symm : E →L[ℝ] E).le_opNorm _
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (A w), norm_nonneg (e.symm : E →L[ℝ] E)]

/-- **A zero with injective derivative is isolated.** -/
theorem exists_ne_zero_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {A : E →L[ℝ] E} {z : E} (hf : HasFDerivAt f A z)
    (hz : f z = 0) (hA : Function.Injective A) :
    ∃ ε > 0, ∀ v, dist v z < ε → v ≠ z → f v ≠ 0 := by
  obtain ⟨c, hc, hcA⟩ := exists_pos_le_norm_apply hA
  have := hf.isLittleO.def (c := c / 2) (by positivity)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨ε, hε, fun v hv hvz h => ?_⟩
  have h1 := hball hv
  rw [hz, h, sub_zero, zero_sub, norm_neg] at h1
  have h2 := hcA (v - z)
  have h3 : 0 < ‖v - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hvz)
  nlinarith

/-- A compact set of isolated points is finite. -/
theorem finite_of_isolated {E : Type*} [MetricSpace E] {S : Set E} (hS : IsCompact S)
    (hiso : ∀ z ∈ S, ∃ ε > 0, ∀ v ∈ S, dist v z < ε → v = z) : S.Finite := by
  choose! ε hε hiso' using hiso
  obtain ⟨t, htS, hcover⟩ := hS.elim_nhds_subcover (fun z => ball z (ε z))
    (fun z hz => ball_mem_nhds z (hε z hz))
  refine t.finite_toSet.subset fun v hv => ?_
  obtain ⟨z, hz, hvz⟩ := mem_iUnion₂.1 (hcover hv)
  rw [hiso' z (htS z hz) v hv hvz]
  exact hz

end SemiflowHomotopy
