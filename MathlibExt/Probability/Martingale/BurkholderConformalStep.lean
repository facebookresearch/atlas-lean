/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderConformalSmooth
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# One step of the conformal scheme decreases `U_η` up to `o(h²)`

`BurkholderConformalSmooth` shows that the averaged Hessian of the smoothed Bañuelos–Janakiraman
function `U_η` along the `{1, i, -1, -i}` step is nonpositive at every point. Here that
second-order statement becomes a statement about `U_η` itself, for steps of size `h`:

`∑ⱼ U_η(x + h Hⱼ, y + h Kⱼ) ≤ n · U_η(x, y) + n ε h² / 2`

for `|h| ≤ δ`, where `δ` depends only on `p`, `η`, `ε` and a bound `R` on `x, y, Hⱼ, Kⱼ`
(`sum_smoothU_le`, and `sum_smoothU_step_le` for the step itself). This is the per-step
Taylor estimate of the discrete scheme: summed over `N ≈ T/h²` steps, the error is `≤ T ε/2`,
locally uniformly, with `ε` arbitrary.

The route: a one-sided second-order Taylor bound (`taylor_two_le`), the first-order terms
cancel because `∑ Hⱼ = ∑ Kⱼ = 0` (the first derivative is linear in the direction), the
second derivative scales as `h²` (`hessFormη_smul`), and `hessFormη` is continuous on
`ℂ⁴` (`continuous_hessFormη`), hence uniformly continuous on balls.

## Main results

* `taylor_two_le`: `g'' ≤ g''(0) + M` on `[0, 1]` gives `g 1 ≤ g 0 + g' 0 + (g''(0) + M)/2`.
* `continuous_hessFormη`, `hessFormη_unif`.
* `sum_smoothU_le`, `sum_smoothU_step_le`.
-/

open Complex ComplexConjugate Set

/-! ### A one-sided second-order Taylor bound -/

/-- If `g'' ≤ c` on `[0, 1]`, then `g 1 ≤ g 0 + g'(0) + c/2`. -/
theorem taylor_two_le {g g1 g2 : ℝ → ℝ} {c : ℝ} (hg : ∀ t, HasDerivAt g (g1 t) t)
    (hg1 : ∀ t, HasDerivAt g1 (g2 t) t) (hc : ∀ t ∈ Icc (0 : ℝ) 1, g2 t ≤ c) :
    g 1 ≤ g 0 + g1 0 + c / 2 := by
  -- `k t = g1 t - g1 0 - c t` is antitone on `[0, 1]` and vanishes at `0`.
  set k : ℝ → ℝ := fun t => g1 t - g1 0 - c * t with hk
  have hkd : ∀ t, HasDerivAt k (g2 t - c) t := fun t => by
    have := ((hg1 t).sub_const (g1 0)).sub ((hasDerivAt_id t).const_mul c)
    convert this using 1
    · ext s; simp [hk]
    · ring
  have hkanti : AntitoneOn k (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t _ => (hkd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hkd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hkd t).deriv]
      have := hc t (interior_subset ht)
      linarith
  have hk0 : k 0 = 0 := by simp [hk]
  -- `l t = g t - g 0 - g1 0 t - c t²/2` has derivative `k t ≤ 0`.
  set l : ℝ → ℝ := fun t => g t - g 0 - g1 0 * t - c / 2 * t ^ 2 with hl
  have hld : ∀ t, HasDerivAt l (k t) t := fun t => by
    have := (((hg t).sub_const (g 0)).sub ((hasDerivAt_id t).const_mul (g1 0))).sub
      ((hasDerivAt_pow 2 t).const_mul (c / 2))
    convert this using 1
    · ext s; simp [hl]
    · simp [hk]; ring
  have hlanti : AntitoneOn l (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t _ => (hld t).continuousAt.continuousWithinAt
    · exact fun t _ => (hld t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hld t).deriv, ← hk0]
      exact hkanti (left_mem_Icc.mpr zero_le_one) (interior_subset ht) (interior_subset ht).1
  have := hlanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [hl] at this
  linarith

/-! ### Continuity and scaling of `hessFormη` -/

lemma continuous_smoothNorm (η : ℝ) : Continuous (smoothNorm η) := by
  unfold smoothNorm
  fun_prop

/-- `hessFormη` is jointly continuous in the point and the direction. -/
theorem continuous_hessFormη (p : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Continuous fun q : ℂ × ℂ × ℂ × ℂ => hessFormη p η q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rw [continuous_iff_continuousAt]
  intro q
  have h2 := smoothNorm_pos hη q.2.1
  have h3 := smoothNorm_pos hη q.1
  have h1 : 0 < smoothNorm η q.1 + smoothNorm η q.2.1 := by positivity
  have c1 := continuous_smoothNorm η
  have c2 : Continuous Complex.re := Complex.continuous_re
  have c3 : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  unfold hessFormη bjΦaa bjΦa1 bjΦab bjΦbb bjΦb radη
  simp only
  fun_prop (disch := first | exact Or.inl h1.ne' | exact h2.ne' | exact h3.ne')

/-- `radη` is linear in the direction. -/
lemma radη_mul (η : ℝ) (x H : ℂ) (h : ℝ) : radη η x (h * H) = h * radη η x H := by
  unfold radη
  rw [mul_assoc, Complex.re_ofReal_mul]
  ring

/-- `hessFormη` is quadratic in the direction. -/
lemma hessFormη_smul (p η : ℝ) (x y H K : ℂ) (h : ℝ) :
    hessFormη p η x y (h * H) (h * K) = h ^ 2 * hessFormη p η x y H K := by
  unfold hessFormη
  simp only [radη_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **Uniform continuity of `hessFormη` along short segments**, on a ball. -/
theorem hessFormη_unif (p : ℝ) {η : ℝ} (hη : η ≠ 0) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y H K : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖H‖ ≤ R → ‖K‖ ≤ R → ∀ t : ℝ, |t| ≤ δ →
      hessFormη p η (x + t * H) (y + t * K) H K ≤ hessFormη p η x y H K + ε := by
  set S : Set (ℂ × ℂ × ℂ × ℂ) := Metric.closedBall 0 (R + R)
  have hU := (isCompact_closedBall (0 : ℂ × ℂ × ℂ × ℂ) (R + R)).uniformContinuousOn_of_continuous
    (continuous_hessFormη p hη).continuousOn
  obtain ⟨d, hd, hdU⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  have hR : ∀ q : ℂ × ℂ × ℂ × ℂ, ‖q.1‖ ≤ R + R → ‖q.2.1‖ ≤ R + R → ‖q.2.2.1‖ ≤ R + R →
      ‖q.2.2.2‖ ≤ R + R → q ∈ S := fun q h1 h2 h3 h4 => by
    simp only [S, Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le h1 (max_le h2 (max_le h3 h4))
  have hR1 : 0 < |R| + 1 := by positivity
  refine ⟨min 1 (d / (|R| + 1) / 2), by positivity, ?_⟩
  intro x y H K hx hy hH hK t ht
  have hR0 : 0 ≤ R := (norm_nonneg x).trans hx
  have ht1 : |t| ≤ 1 := ht.trans (min_le_left _ _)
  have htd : |t| * R < d := by
    have h2 : |t| ≤ d / (|R| + 1) / 2 := ht.trans (min_le_right _ _)
    rw [abs_of_nonneg hR0] at hR1 h2
    calc |t| * R ≤ d / (R + 1) / 2 * R := mul_le_mul_of_nonneg_right h2 hR0
      _ = d / 2 * (R / (R + 1)) := by ring
      _ < d := by
        have : R / (R + 1) < 1 := (div_lt_one hR1).mpr (by linarith)
        nlinarith
  have hline : ∀ (u V : ℂ), ‖u‖ ≤ R → ‖V‖ ≤ R → ‖u + t * V‖ ≤ R + R := fun u V hu hV => by
    calc ‖u + t * V‖ ≤ ‖u‖ + |t| * ‖V‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R + 1 * R := by gcongr
      _ = R + R := by ring
  have hq' := hR (x + t * H, y + t * K, H, K) (hline x H hx hH) (hline y K hy hK)
    (by simp only; linarith) (by simp only; linarith)
  have hq := hR (x, y, H, K) (by simp only; linarith) (by simp only; linarith)
    (by simp only; linarith) (by simp only; linarith)
  have hdist : dist (x + t * H, y + t * K, H, K) (x, y, H, K) < d := by
    rw [dist_eq_norm]
    simp only [Prod.mk_sub_mk, add_sub_cancel_left, sub_self, Prod.norm_def, norm_zero,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine lt_of_le_of_lt ?_ htd
    have hH' : |t| * ‖H‖ ≤ |t| * R := by gcongr
    have hK' : |t| * ‖K‖ ≤ |t| * R := by gcongr
    have : 0 ≤ |t| * R := by positivity
    simpa using max_le hH' (max_le hK' this)
  have := hdU _ hq' _ hq hdist
  rw [Real.dist_eq] at this
  simp only at this
  linarith [le_abs_self (hessFormη p η (x + t * H) (y + t * K) H K - hessFormη p η x y H K)]

/-! ### The step estimate -/

/-- `radη` is additive in the direction. -/
lemma sum_radη {ι : Type*} (s : Finset ι) (η : ℝ) (x : ℂ) (H : ι → ℂ) :
    ∑ j ∈ s, radη η x (H j) = radη η x (∑ j ∈ s, H j) := by
  unfold radη
  rw [← Finset.sum_div, Finset.sum_mul, Complex.re_sum]

/-- The first derivative of `U_η` at the start of the line is linear in the direction, so it
averages out over a step with `∑ Hⱼ = ∑ Kⱼ = 0`. -/
lemma sum_lineUη1_zero {ι : Type*} (s : Finset ι) (p η : ℝ) (x y : ℂ) (H K : ι → ℂ)
    (hH : ∑ j ∈ s, H j = 0) (hK : ∑ j ∈ s, K j = 0) :
    ∑ j ∈ s, lineUη1 p η x y (H j) (K j) 0 = 0 := by
  unfold lineUη1
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_radη, sum_radη, hH, hK]
  simp [radη]

/-- **One step decreases `U_η` up to `o(h²)`, uniformly on a ball.** If the directions
`(Hⱼ, Kⱼ)` sum to zero and their averaged Hessian is nonpositive at `(x, y)`, then for
`|h| ≤ δ` the step `(x, y) ↦ (x + h Hⱼ, y + h Kⱼ)` raises `∑ⱼ U_η` by at most `n ε h²/2`, with
`δ` depending only on `p`, `η`, `R`, `ε`. -/
theorem sum_smoothU_le {ι : Type*} (p : ℝ) {η : ℝ} (hη : η ≠ 0) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (s : Finset ι) (x y : ℂ) (H K : ι → ℂ), ‖x‖ ≤ R → ‖y‖ ≤ R →
      (∀ j ∈ s, ‖H j‖ ≤ R ∧ ‖K j‖ ≤ R) → ∑ j ∈ s, H j = 0 → ∑ j ∈ s, K j = 0 →
      ∑ j ∈ s, hessFormη p η x y (H j) (K j) ≤ 0 → ∀ h : ℝ, |h| ≤ δ →
        ∑ j ∈ s, smoothU p η (x + h * H j) (y + h * K j) ≤
          s.card * smoothU p η x y + s.card * (ε * h ^ 2 / 2) := by
  obtain ⟨δ, hδ, hU⟩ := hessFormη_unif p hη R hε
  refine ⟨δ, hδ, fun s x y H K hx hy hHK hH hK hF h hh => ?_⟩
  have step : ∀ j ∈ s, smoothU p η (x + h * H j) (y + h * K j) ≤ smoothU p η x y
      + lineUη1 p η x y (h * H j) (h * K j) 0
      + h ^ 2 * (hessFormη p η x y (H j) (K j) + ε) / 2 := by
    intro j hj
    have := taylor_two_le (g := fun t : ℝ => smoothU p η (x + t * (h * H j)) (y + t * (h * K j)))
      (hasDerivAt_smoothU_line hη x y _ _) (hasDerivAt_lineUη1 hη x y _ _) (c := h ^ 2 *
        (hessFormη p η x y (H j) (K j) + ε)) (by
        intro t ht
        have e1 : x + t * (h * H j) = x + ((t * h : ℝ) : ℂ) * H j := by push_cast; ring
        have e2 : y + t * (h * K j) = y + ((t * h : ℝ) : ℂ) * K j := by push_cast; ring
        rw [e1, e2, hessFormη_smul]
        have hth : |t * h| ≤ δ := by
          rw [abs_mul, abs_of_nonneg ht.1]
          calc t * |h| ≤ 1 * |h| := by gcongr; exact ht.2
            _ ≤ δ := by linarith
        exact mul_le_mul_of_nonneg_left
          (hU x y (H j) (K j) hx hy (hHK j hj).1 (hHK j hj).2 _ hth) (sq_nonneg h))
    simpa using this
  calc ∑ j ∈ s, smoothU p η (x + h * H j) (y + h * K j)
      ≤ ∑ j ∈ s, (smoothU p η x y + lineUη1 p η x y (h * H j) (h * K j) 0
          + h ^ 2 * (hessFormη p η x y (H j) (K j) + ε) / 2) := Finset.sum_le_sum step
    _ = ∑ j ∈ s, smoothU p η x y + ∑ j ∈ s, lineUη1 p η x y (h * H j) (h * K j) 0
          + (∑ j ∈ s, h ^ 2 / 2 * hessFormη p η x y (H j) (K j) + ∑ j ∈ s, ε * h ^ 2 / 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ s.card * smoothU p η x y + s.card * (ε * h ^ 2 / 2) := by
      rw [sum_lineUη1_zero s p η x y _ _ (by rw [← Finset.mul_sum, hH, mul_zero])
        (by rw [← Finset.mul_sum, hK, mul_zero]), ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have : h ^ 2 / 2 * ∑ j ∈ s, hessFormη p η x y (H j) (K j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hF
      linarith

lemma sum_stepH (α β δ : ℂ) : ∑ j, stepH α β δ j = 0 := by
  simp [Fin.sum_univ_four, stepH, stepDir]
  ring

lemma sum_stepK (κ α : ℂ) : ∑ j, stepK κ α j = 0 := by
  simp [Fin.sum_univ_four, stepK, stepDir]

lemma norm_stepDir (j : Fin 4) : ‖stepDir j‖ = 1 := by
  fin_cases j <;> simp [stepDir]

lemma norm_stepH_le (α β δ : ℂ) (j : Fin 4) : ‖stepH α β δ j‖ ≤ ‖α‖ + ‖β‖ + ‖δ‖ := by
  unfold stepH
  calc ‖α * stepDir j + β * stepDir j ^ 2 + δ * conj (stepDir j)‖
      ≤ ‖α * stepDir j‖ + ‖β * stepDir j ^ 2‖ + ‖δ * conj (stepDir j)‖ := norm_add₃_le
    _ = ‖α‖ + ‖β‖ + ‖δ‖ := by simp [norm_stepDir]

lemma norm_stepK (κ α : ℂ) (j : Fin 4) : ‖stepK κ α j‖ = ‖κ‖ * ‖α‖ := by
  simp [stepK, norm_stepDir]

/-- **The `{1, i, -1, -i}` step of the conformal scheme raises the average of `U_η` by at most
`ε h²/2`**, for `|h| ≤ δ`, uniformly over `|x|, |y|, |α| + |β| + |δ|, |κ α| ≤ R` and every
transform constant `κ` with `p|κ|² ≤ 2(p-1)` (the sharp Bañuelos–Janakiraman range). -/
theorem sum_smoothU_step_le {p η : ℝ} (hp : 2 ≤ p) (hη : η ≠ 0) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y α β γ κ : ℂ), ‖x‖ ≤ R → ‖y‖ ≤ R → ‖α‖ + ‖β‖ + ‖γ‖ ≤ R → ‖κ‖ * ‖α‖ ≤ R →
      p * ‖κ‖ ^ 2 ≤ 2 * (p - 1) → ∀ h : ℝ, |h| ≤ δ →
        (∑ j, smoothU p η (x + h * stepH α β γ j) (y + h * stepK κ α j)) / 4 ≤
          smoothU p η x y + ε * h ^ 2 / 2 := by
  obtain ⟨δ, hδ, hS⟩ := sum_smoothU_le (ι := Fin 4) p hη R hε
  refine ⟨δ, hδ, fun x y α β γ κ hx hy hH hK hκ h hh => ?_⟩
  have := hS Finset.univ x y (stepH α β γ) (stepK κ α) hx hy
    (fun j _ => ⟨(norm_stepH_le α β γ j).trans hH, (norm_stepK κ α j).le.trans hK⟩)
    (sum_stepH α β γ) (sum_stepK κ α) (sum_hessFormη_step_nonpos hp hη x y α β γ κ hκ) h hh
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at this
  linarith

end MathlibExt.Probability.Martingale.BurkholderConformal
