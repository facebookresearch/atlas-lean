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

* J. Hofbauer, "An index theorem for dissipative semiflows", Rocky Mountain Journal of
  Mathematics 20 (1990), 1017–1031, which compares the index of an equilibrium with that of a
  time-`τ` map; the deformation below follows the same idea.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MathlibExt.Analysis.InnerProductSpace.ConvexProjection

namespace GlobalDeterminantCriterion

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
      have : ∀ᶠ q in 𝓝 q₀, T * (q.1 : ℝ) ≠ 0 :=
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).continuousAt.eventually_ne
          ht₀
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

end GlobalDeterminantCriterion
