/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderConformalMultiplier

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# The near/far split of the starts

The per-start pairing bound `beurScheme_pairing_le` carries an ADDITIVE error `ε` for every start
`z`, so it cannot be integrated over all of `ℂ` directly. This file integrates it anyway, by
splitting the starts at a radius `R`:

* **near** `|z| ≤ R`: the per-start bound, then Hölder in `z` (`integral_rpow_mul_rpow_le`); the
  additive errors cost `ε |B_R|`, which is small once `ε` is chosen after `R`;
* **far** `|z| > R`: Cauchy–Schwarz along the walk, the `L²` size of the transform
  `E_z|Y_N|² ≤ |κ|² E_z|f(W_N)|²` (`pathAvg_sq_snd_beurScheme_le`, conformal subordination in
  `L²`), and the Chebyshev tail `∫_{|z|>R} E_z|g(W_N)|² ≤ K² |B_S| T/(R-S)²`
  (`setIntegral_pathAvg_far_le`) for `g` supported in `B_S`. Neither depends on the step `h`.

The result (`beurScheme_integral_pairing_le`): for `0 < |h| ≤ δ` and `N h² = T`,
`|∫ E_z Re(Y_N · conj g(W_N)) dz| ≤ ((p-1)^p ‖f‖_p^p + η)^{1/p} ‖g‖_q + η`.

## Main results

* `walkPt_eq_add`, `pathAvg_sq_walkPt_le` (`E|W_N - z|² ≤ N h²`).
* `ConfScheme.pathAvg_sq_snd_sub_le`, `pathAvg_sq_snd_beurScheme_le`.
* `continuous_pathAvg_walkPt`, `integral_rpow_mul_rpow_le` (`integrable_pathAvg_walkPt` is in
  `BurkholderConformalMultiplier`).
* `setIntegral_pathAvg_far_le`, `beurScheme_integral_pairing_le`.
-/

open Complex ComplexConjugate Filter Topology MeasureTheory

/-! ### The walk as a translate -/

lemma walkPt_eq_add (h : ℝ) (z : ℂ) : ∀ σ : List (Fin 4), walkPt h z σ = z + walkPt h 0 σ
  | [] => by simp [walkPt]
  | j :: σ => by simp only [walkPt, walkPt_eq_add h z σ]; ring

/-- The second moment of the walk's displacement: `E|W_N - z|² ≤ N h²`. -/
lemma pathAvg_sq_walkPt_le (h : ℝ) (N : ℕ) :
    pathAvg N (fun σ => ‖walkPt h 0 σ‖ ^ 2) ≤ N * h ^ 2 := by
  have H := pathAvg_le_of_step (fun σ => ‖walkPt h 0 σ‖ ^ 2) (fun _ => h ^ 2) (fun σ => by
    have := avg_norm_sq_step (walkPt h 0 σ) stepDir (by simp [Fin.sum_univ_four, stepDir]) h
    simp only [walkPt]
    rw [this]
    simp [norm_stepDir]) N
  simpa [walkPt, pathAvg_const] using H

/-! ### The `L²` size of the transform -/

/-- **Conformal subordination in `L²`**: if `‖κ‖ ≤ k` on every history, then
`E|Y_N|² - k² E|X_N|² ≤ |Y_0|² - k² |X_0|²` (the `Y`-step moves the `ε`-mode only). -/
theorem ConfScheme.pathAvg_sq_snd_sub_le (S : ConfScheme) (h : ℝ) (z₀ : ℂ × ℂ) {k : ℝ}
    (hk : ∀ σ, ‖S.κ σ‖ ≤ k) (N : ℕ) :
    pathAvg N (fun σ => ‖(S.pos h z₀ σ).2‖ ^ 2 - k ^ 2 * ‖(S.pos h z₀ σ).1‖ ^ 2) ≤
      ‖z₀.2‖ ^ 2 - k ^ 2 * ‖z₀.1‖ ^ 2 := by
  have H := pathAvg_le_of_step
    (fun σ => ‖(S.pos h z₀ σ).2‖ ^ 2 - k ^ 2 * ‖(S.pos h z₀ σ).1‖ ^ 2) (fun _ => 0) (fun σ => by
      have h1 := avg_norm_sq_step (S.pos h z₀ σ).1 _ (sum_stepH (S.α σ) (S.β σ) (S.γ σ)) h
      have h2 := avg_norm_sq_step (S.pos h z₀ σ).2 _ (sum_stepK (S.κ σ) (S.α σ)) h
      have n1 := sum_norm_stepH_sq (S.α σ) (S.β σ) (S.γ σ)
      have n2 := sum_norm_stepK_sq (S.κ σ) (S.α σ)
      simp only [one_mul] at n1 n2
      rw [n1] at h1
      rw [n2] at h2
      simp only [ConfScheme.pos, ConfScheme.step, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sub_div, mul_div_assoc, h1, h2]
      have hκ : ‖S.κ σ‖ ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hk σ) 2
      have hα := sq_nonneg ‖S.α σ‖
      have hβ := sq_nonneg ‖S.β σ‖
      have hγ := sq_nonneg ‖S.γ σ‖
      have hh := sq_nonneg h
      nlinarith [mul_le_mul_of_nonneg_right hκ hα, mul_nonneg hh (add_nonneg hβ hγ),
        mul_nonneg hh (mul_nonneg (sq_nonneg k) (add_nonneg hβ hγ)),
        mul_nonneg hh (mul_nonneg (sub_nonneg.2 hκ) hα)]) N
  simpa [ConfScheme.pos, pathAvg_const] using H

/-- For the Beurling scheme: `E_z|Y_N|² ≤ |κ|² E_z|f(W_N)|²`. -/
theorem pathAvg_sq_snd_beurScheme_le {h : ℝ} (hh : h ≠ 0) (N : ℕ) (f : ℂ → ℂ) (κ z : ℂ) :
    pathAvg N (fun σ => ‖((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2‖ ^ 2) ≤
      ‖κ‖ ^ 2 * pathAvg N (fun σ => ‖f (walkPt h z σ)‖ ^ 2) := by
  have H := (beurScheme h N f κ z).pathAvg_sq_snd_sub_le h (heatIt h f N z, 0)
    (k := ‖κ‖) (fun _ => le_rfl) N
  rw [pathAvg_sub, pathAvg_mul_const] at H
  rw [pathAvg_congr N (f := fun σ => ‖f (walkPt h z σ)‖ ^ 2)
    (g := fun σ => ‖((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).1‖ ^ 2)
    (fun σ hσ => by rw [pos_fst_beurScheme_length hh N f κ z σ hσ])]
  have : 0 ≤ ‖κ‖ ^ 2 * ‖heatIt h f N z‖ ^ 2 := by positivity
  simp at H
  linarith

/-! ### Continuity and integrability in the start -/

lemma continuous_rAvg (h : ℝ) {F : ℂ → ℝ} (hF : Continuous F) : Continuous (rAvg h F) :=
  (continuous_finsetSum _ fun _ _ => hF.comp (continuous_id.add continuous_const)).div_const 4

lemma continuous_pathAvg_walkPt (h : ℝ) :
    ∀ (n : ℕ) {F : ℂ → ℝ}, Continuous F →
      Continuous (fun z => pathAvg n (fun σ => F (walkPt h z σ)))
  | 0, F, hF => by simpa [pathAvg, walkPt] using hF
  | n + 1, F, hF => by
    change Continuous fun z => pathAvg n (fun σ => rAvg h F (walkPt h z σ))
    exact continuous_pathAvg_walkPt h n (continuous_rAvg h hF)

/-! ### Hölder in the start -/

/-- Hölder's inequality in the form `∫ A^{1/p} B^{1/q} ≤ (∫ A)^{1/p} (∫ B)^{1/q}` for nonnegative
integrable `A`, `B`, with integrability of the left side. -/
theorem integral_rpow_mul_rpow_le {μ : Measure ℂ} {p q : ℝ} (hpq : p.HolderConjugate q)
    {A B : ℂ → ℝ} (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z) (hAi : Integrable A μ)
    (hBi : Integrable B μ) :
    Integrable (fun z => A z ^ (1 / p) * B z ^ (1 / q)) μ ∧
      ∫ z, A z ^ (1 / p) * B z ^ (1 / q) ∂μ ≤
        (∫ z, A z ∂μ) ^ (1 / p) * (∫ z, B z ∂μ) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have eA : ∀ z, (A z ^ (1 / p)) ^ p = A z := fun z => by
    rw [← Real.rpow_mul (hA z), one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have eB : ∀ z, (B z ^ (1 / q)) ^ q = B z := fun z => by
    rw [← Real.rpow_mul (hB z), one_div, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
  have mA : AEStronglyMeasurable (fun z => A z ^ (1 / p)) μ :=
    (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable hAi.1
  have mB : AEStronglyMeasurable (fun z => B z ^ (1 / q)) μ :=
    (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable hBi.1
  have LA : MemLp (fun z => A z ^ (1 / p)) (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff mA (by simp [hp0]) (by simp),
      ENNReal.toReal_ofReal hp0.le]
    refine hAi.congr (ae_of_all _ fun z => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hA z) _), eA]
  have LB : MemLp (fun z => B z ^ (1 / q)) (ENNReal.ofReal q) μ := by
    rw [← integrable_norm_rpow_iff mB (by simp [hq0]) (by simp),
      ENNReal.toReal_ofReal hq0.le]
    refine hBi.congr (ae_of_all _ fun z => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hB z) _), eB]
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' ((hAi.div_const p).add (hBi.div_const q)) (mA.mul mB)
      (ae_of_all _ fun z => ?_)
    have y := Real.young_inequality_of_nonneg (Real.rpow_nonneg (hA z) (1 / p))
      (Real.rpow_nonneg (hB z) (1 / q)) hpq
    rw [eA, eB] at y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hA z) _)
      (Real.rpow_nonneg (hB z) _))]
    exact y
  · have H := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all _ fun z => Real.rpow_nonneg (hA z) (1 / p))
      (ae_of_all _ fun z => Real.rpow_nonneg (hB z) (1 / q)) LA LB
    simpa only [eA, eB] using H

/-! ### The far starts -/

/-- **The tail of the far starts.** If `0 ≤ G ≤ K` vanishes off the ball of radius `S < R`, then
`∫_{|z| > R} E_z G(W_N) dz ≤ K |B_S| N h² / (R - S)²` (Chebyshev on the displacement), uniformly
in the step size. -/
theorem setIntegral_pathAvg_far_le (h : ℝ) (N : ℕ) {G : ℂ → ℝ} {K S R : ℝ}
    (hG0 : ∀ w, 0 ≤ G w) (hGK : ∀ w, G w ≤ K) (hSR : S < R) (hsupp : ∀ w, S < ‖w‖ → G w = 0) :
    ∫ z in (Metric.closedBall (0 : ℂ) R)ᶜ, pathAvg N (fun σ => G (walkPt h z σ)) ≤
      K * volume.real (Metric.closedBall (0 : ℂ) S) * (N * h ^ 2 / (R - S) ^ 2) := by
  classical
  have hK : 0 ≤ K := (hG0 0).trans (hGK 0)
  have hRS : 0 < R - S := sub_pos.2 hSR
  set BS := Metric.closedBall (0 : ℂ) S
  set c : List (Fin 4) → ℝ := fun σ => if R - S ≤ ‖walkPt h 0 σ‖ then 1 else 0
  set Φ : ℂ → ℝ := fun z =>
    pathAvg N (fun σ => K * c σ * BS.indicator 1 (z + walkPt h 0 σ))
  have hc0 : ∀ σ, 0 ≤ c σ := fun σ => by simp only [c]; split_ifs <;> norm_num
  have hpt : ∀ z ∈ (Metric.closedBall (0 : ℂ) R)ᶜ,
      pathAvg N (fun σ => G (walkPt h z σ)) ≤ Φ z := by
    intro z hz
    refine pathAvg_mono N fun σ _ => ?_
    rw [walkPt_eq_add]
    have hz' : R < ‖z‖ := by simpa using hz
    by_cases hw : S < ‖z + walkPt h 0 σ‖
    · rw [hsupp _ hw]
      have : 0 ≤ BS.indicator (1 : ℂ → ℝ) (z + walkPt h 0 σ) :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have := hc0 σ
      positivity
    · push Not at hw
      have hmem : z + walkPt h 0 σ ∈ BS := by simpa [BS] using hw
      have hd : R - S ≤ ‖walkPt h 0 σ‖ := by
        have := norm_sub_le (z + walkPt h 0 σ) z
        rw [add_sub_cancel_left] at this
        have := norm_sub_norm_le z (-(walkPt h 0 σ))
        rw [sub_neg_eq_add, norm_neg] at this
        linarith
      simp only [c, ite_eq_left_of_eq_true _ _ (eq_true hd), Set.indicator_of_mem hmem,
        Pi.one_apply, mul_one]
      exact hGK _
  have hBSfin : volume BS ≠ ⊤ := measure_closedBall_lt_top.ne
  have hInt : ∀ σ : List (Fin 4),
      Integrable (fun z => K * c σ * BS.indicator 1 (z + walkPt h 0 σ)) := fun σ =>
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const hBSfin)).comp_add_right _ |>.const_mul _
  have hΦi : Integrable Φ := by
    simp only [Φ, pathAvg_eq_sum]
    exact (integrable_finsetSum _ fun σ _ => hInt σ).div_const _
  have hΦ : ∫ z, Φ z = K * volume.real BS * pathAvg N c := by
    simp only [Φ, pathAvg_eq_sum]
    rw [integral_div, integral_finsetSum _ fun σ _ => hInt σ]
    simp only [integral_const_mul,
      integral_add_right_eq_self (fun z => BS.indicator (1 : ℂ → ℝ) z)]
    rw [integral_indicator_one Metric.isClosed_closedBall.measurableSet, mul_div_assoc',
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hc : pathAvg N c ≤ N * h ^ 2 / (R - S) ^ 2 := by
    calc pathAvg N c ≤ pathAvg N (fun σ => ‖walkPt h 0 σ‖ ^ 2 / (R - S) ^ 2) :=
          pathAvg_mono N fun σ _ => by
            simp only [c]
            split_ifs with hd
            · rw [le_div_iff₀ (by positivity), one_mul]
              exact pow_le_pow_left₀ hRS.le hd 2
            · positivity
      _ = pathAvg N (fun σ => ‖walkPt h 0 σ‖ ^ 2) / (R - S) ^ 2 := by
          simp only [div_eq_mul_inv]
          rw [show (fun σ => ‖walkPt h 0 σ‖ ^ 2 * ((R - S) ^ 2)⁻¹) =
            fun σ => ((R - S) ^ 2)⁻¹ * ‖walkPt h 0 σ‖ ^ 2 from funext fun _ => mul_comm _ _,
            pathAvg_mul_const, mul_comm]
      _ ≤ N * h ^ 2 / (R - S) ^ 2 := by
          gcongr
          exact pathAvg_sq_walkPt_le h N
  have hmeas : MeasurableSet (Metric.closedBall (0 : ℂ) R)ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  have hΦ0 : ∀ z, 0 ≤ Φ z := fun z => pathAvg_nonneg N fun σ => by
    have : 0 ≤ BS.indicator (1 : ℂ → ℝ) (z + walkPt h 0 σ) :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have := hc0 σ
    positivity
  calc ∫ z in (Metric.closedBall (0 : ℂ) R)ᶜ, pathAvg N (fun σ => G (walkPt h z σ))
      ≤ ∫ z in (Metric.closedBall (0 : ℂ) R)ᶜ, Φ z :=
        integral_mono_of_nonneg (ae_of_all _ fun z => pathAvg_nonneg N fun σ => hG0 _)
          hΦi.integrableOn ((ae_restrict_iff' hmeas).2 (ae_of_all _ hpt))
    _ ≤ ∫ z, Φ z := setIntegral_le_integral hΦi (ae_of_all _ hΦ0)
    _ = K * volume.real BS * pathAvg N c := hΦ
    _ ≤ K * volume.real BS * (N * h ^ 2 / (R - S) ^ 2) := by
        gcongr

/-! ### The near/far split -/

/-- **The pairing integrated over all starts (near/far split).** For `p ≥ 2` with conjugate `q`,
bounds `M`, `L` on `f` and its Lipschitz constant, `F₂` on `‖f‖₂²`, `K` on `g` and a radius `S`
outside which `g` vanishes, a time `T`, a transform constant in the sharp range and `η > 0`, there
is `δ > 0` such that for `0 < |h| ≤ δ` and `N h² = T`:
`|∫ E_z Re(Y_N · conj g(W_N)) dz| ≤ ((p-1)^p ‖f‖_p^p + η)^{1/p} ‖g‖_q + η`.

Near starts `|z| ≤ R` use the per-start R5 bound (`beurScheme_pairing_le`, additive error `ε`) and
Hölder in `z`; far starts use Cauchy–Schwarz, `E_z|Y_N|² ≤ |κ|² E_z|f(W_N)|²`
(`pathAvg_sq_snd_beurScheme_le`) and the Chebyshev tail (`setIntegral_pathAvg_far_le`), which do
not depend on `h`. The radius `R` is chosen first (from `F₂, K, S, T`), then `ε` from `R`. -/
theorem beurScheme_integral_pairing_le {p q : ℝ} (hp : 2 ≤ p) (hpq : p.HolderConjugate q)
    {L M K S T F₂ : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hF₂ : 0 ≤ F₂) {κ : ℂ} (hκ : p * ‖κ‖ ^ 2 ≤ 2 * (p - 1)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ f g : ℂ → ℂ, (∀ w, ‖f w‖ ≤ M) → (∀ w w', ‖f w - f w'‖ ≤ L * ‖w - w'‖) →
      Integrable (fun w => ‖f w‖ ^ p) → Integrable (fun w => ‖f w‖ ^ 2) →
      ∫ w, ‖f w‖ ^ 2 ≤ F₂ → Continuous g → (∀ w, ‖g w‖ ≤ K) → (∀ w, S < ‖w‖ → g w = 0) →
      ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ∀ N : ℕ, N * h ^ 2 = T →
        |∫ z, pathAvg N (fun σ => (((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2 *
            conj (g (walkPt h z σ))).re)| ≤
          ((p - 1) ^ p * (∫ w, ‖f w‖ ^ p) + η) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q) + η := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hc0 : 0 ≤ (p - 1) ^ p := Real.rpow_nonneg (by linarith) _
  have hVS : 0 ≤ volume.real (Metric.closedBall (0 : ℂ) S) := measureReal_nonneg
  set A0 := ‖κ‖ ^ 2 * F₂ * (K ^ 2 * volume.real (Metric.closedBall (0 : ℂ) S) * T) with hA0def
  have hA0 : 0 ≤ A0 := by positivity
  set R := S + 2 * Real.sqrt A0 / η + 1 with hRdef
  have hRS0 : 0 ≤ 2 * Real.sqrt A0 / η := by positivity
  have hRS : S < R := by linarith
  set B := Metric.closedBall (0 : ℂ) R with hBdef
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hVB : 0 ≤ volume.real B := measureReal_nonneg
  set ε := η / (2 * (volume.real B + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεVB : volume.real B * ε ≤ η / 2 := by
    rw [hεdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨δ, hδ, H⟩ := beurScheme_pairing_le hp hpq hL hM hK hT hκ hε
  refine ⟨δ, hδ, fun f g hfM hfL hfp hf2 hF2 hgc hgK hgS h hh hhδ N hN => ?_⟩
  -- regularity of `f`, `g`
  have hfc : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact hfL x y).continuous
  have hgcs : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall 0 S)
    fun w hw => hgS w (by simpa using hw)
  have hgq : Integrable (fun w => ‖g w‖ ^ q) := by
    have hcq : Continuous ((fun x : ℝ => x ^ q) ∘ fun w => ‖g w‖) :=
      (Real.continuous_rpow_const hq0.le).comp hgc.norm
    exact hcq.integrable_of_hasCompactSupport
      (hgcs.norm.comp_left (g := fun x : ℝ => x ^ q) (Real.zero_rpow hq0.ne'))
  have hg2 : Integrable (fun w => ‖g w‖ ^ 2) := by
    have hc2 : Continuous ((fun x : ℝ => x ^ 2) ∘ fun w => ‖g w‖) :=
      (continuous_pow 2).comp hgc.norm
    exact hc2.integrable_of_hasCompactSupport
      (hgcs.norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  -- the averaged quantities as functions of the start
  set a : ℂ → ℝ := fun z => pathAvg N (fun σ => ‖f (walkPt h z σ)‖ ^ p) with ha
  set b : ℂ → ℝ := fun z => pathAvg N (fun σ => ‖g (walkPt h z σ)‖ ^ q) with hb
  set a₂ : ℂ → ℝ := fun z => pathAvg N (fun σ => ‖f (walkPt h z σ)‖ ^ 2) with ha₂
  set v : ℂ → ℝ := fun z => pathAvg N (fun σ => ‖g (walkPt h z σ)‖ ^ 2) with hv
  set P : ℂ → ℝ := fun z => pathAvg N (fun σ =>
    (((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2 * conj (g (walkPt h z σ))).re)
    with hP
  have ha0 : ∀ z, 0 ≤ a z := fun z => pathAvg_nonneg N fun σ => by positivity
  have hb0 : ∀ z, 0 ≤ b z := fun z => pathAvg_nonneg N fun σ => by positivity
  have ha₂0 : ∀ z, 0 ≤ a₂ z := fun z => pathAvg_nonneg N fun σ => by positivity
  have hv0 : ∀ z, 0 ≤ v z := fun z => pathAvg_nonneg N fun σ => by positivity
  have hac : Continuous a :=
    continuous_pathAvg_walkPt h N (hfc.norm.rpow_const fun _ => Or.inr hp0.le)
  have hbc : Continuous b :=
    continuous_pathAvg_walkPt h N (hgc.norm.rpow_const fun _ => Or.inr hq0.le)
  have hai : Integrable a := integrable_pathAvg_walkPt h N hfp
  have hbi : Integrable b := integrable_pathAvg_walkPt h N hgq
  have ha₂i : Integrable a₂ := integrable_pathAvg_walkPt h N hf2
  have hvi : Integrable v := integrable_pathAvg_walkPt h N hg2
  have hIa : ∫ z, a z = ∫ w, ‖f w‖ ^ p := integral_pathAvg_walkPt h N hfp
  have hIb : ∫ z, b z = ∫ w, ‖g w‖ ^ q := integral_pathAvg_walkPt h N hgq
  have hIa₂ : ∫ z, a₂ z = ∫ w, ‖f w‖ ^ 2 := integral_pathAvg_walkPt h N hf2
  -- pointwise bounds
  set near : ℂ → ℝ := fun z => ((p - 1) ^ p * a z + ε) ^ (1 / p) * b z ^ (1 / q) with hnear
  set far : ℂ → ℝ := fun z => (‖κ‖ ^ 2 * a₂ z) ^ (1 / 2 : ℝ) * v z ^ (1 / 2 : ℝ) with hfar
  have hPnear : ∀ z, |P z| ≤ near z + ε := fun z => H f g hfM hfL hgK h hh hhδ N hN z
  have hPfar : ∀ z, |P z| ≤ far z := fun z => by
    have h1 := abs_pathAvg_re_mul_conj_le Real.HolderConjugate.two_two N
      (fun σ => ((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2)
      (fun σ => g (walkPt h z σ))
    simp only [Real.rpow_two] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hv0 z) _))
    exact Real.rpow_le_rpow (pathAvg_nonneg N fun σ => by positivity)
      (pathAvg_sq_snd_beurScheme_le hh N f κ z) (by norm_num)
  set D : ℂ → ℝ := fun z => B.indicator (fun z => near z + ε) z + Bᶜ.indicator far z with hD
  have hPD : ∀ z, |P z| ≤ D z := fun z => by
    by_cases hz : z ∈ B
    · simp only [hD, Set.indicator_of_mem hz, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hz),
        add_zero]
      exact hPnear z
    · simp only [hD, Set.indicator_of_notMem hz, Set.indicator_of_mem (Set.mem_compl hz),
        zero_add]
      exact hPfar z
  -- near part
  have hAc : Continuous fun z => (p - 1) ^ p * a z + ε := (continuous_const.mul hac).add
    continuous_const
  have hAi : IntegrableOn (fun z => (p - 1) ^ p * a z + ε) B :=
    hAc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  obtain ⟨hNi, hNle⟩ := integral_rpow_mul_rpow_le (μ := volume.restrict B) hpq
    (A := fun z => (p - 1) ^ p * a z + ε) (B := b) (fun z => by have := ha0 z; positivity) hb0
    hAi hbi.integrableOn
  have hnearε : IntegrableOn (fun z => near z + ε) B := hNi.add (integrableOn_const
    measure_closedBall_lt_top.ne)
  have hIA : ∫ z in B, ((p - 1) ^ p * a z + ε) ≤ (p - 1) ^ p * (∫ w, ‖f w‖ ^ p) + η := by
    rw [integral_add (hai.integrableOn.const_mul _) (integrableOn_const
      measure_closedBall_lt_top.ne), integral_const_mul, setIntegral_const, smul_eq_mul]
    have hle := setIntegral_le_integral (s := B) hai (ae_of_all _ ha0)
    rw [hIa] at hle
    have := mul_le_mul_of_nonneg_left hle hc0
    simp only [← hBdef]
    linarith
  have hIB : ∫ z in B, b z ≤ ∫ w, ‖g w‖ ^ q := hIb ▸ setIntegral_le_integral hbi (ae_of_all _ hb0)
  have hnearI : ∫ z in B, (near z + ε) ≤
      ((p - 1) ^ p * (∫ w, ‖f w‖ ^ p) + η) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q) + η / 2 := by
    rw [integral_add hNi (integrableOn_const measure_closedBall_lt_top.ne), setIntegral_const,
      smul_eq_mul]
    have hA0' : 0 ≤ ∫ z in B, ((p - 1) ^ p * a z + ε) :=
      setIntegral_nonneg hBm fun z _ => by have := ha0 z; positivity
    have hB0' : 0 ≤ ∫ z in B, b z := setIntegral_nonneg hBm fun z _ => hb0 z
    have h1 : (∫ z in B, ((p - 1) ^ p * a z + ε)) ^ (1 / p) * (∫ z in B, b z) ^ (1 / q) ≤
        ((p - 1) ^ p * (∫ w, ‖f w‖ ^ p) + η) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q) :=
      mul_le_mul (Real.rpow_le_rpow hA0' hIA (by positivity))
        (Real.rpow_le_rpow hB0' hIB (by positivity)) (Real.rpow_nonneg hB0' _)
        (Real.rpow_nonneg (hA0'.trans hIA) _)
    linarith
  -- far part
  have hBc : MeasurableSet Bᶜ := hBm.compl
  obtain ⟨hFi, hFle⟩ := integral_rpow_mul_rpow_le (μ := volume.restrict Bᶜ)
    Real.HolderConjugate.two_two (A := fun z => ‖κ‖ ^ 2 * a₂ z) (B := v)
    (fun z => by have := ha₂0 z; positivity) hv0 (ha₂i.const_mul _).integrableOn hvi.integrableOn
  have hfarI : ∫ z in Bᶜ, far z ≤ η / 2 := by
    have hT1 : ∫ z in Bᶜ, ‖κ‖ ^ 2 * a₂ z ≤ ‖κ‖ ^ 2 * F₂ := by
      rw [integral_const_mul]
      gcongr
      exact (setIntegral_le_integral ha₂i (ae_of_all _ ha₂0)).trans (hIa₂ ▸ hF2)
    have hT2 : ∫ z in Bᶜ, v z ≤
        K ^ 2 * volume.real (Metric.closedBall (0 : ℂ) S) * (N * h ^ 2 / (R - S) ^ 2) :=
      setIntegral_pathAvg_far_le h N (G := fun w => ‖g w‖ ^ 2) (fun w => by positivity)
        (fun w => pow_le_pow_left₀ (norm_nonneg _) (hgK w) 2) hRS
        (fun w hw => by simp [hgS w hw])
    rw [hN] at hT2
    have hX0 : 0 ≤ ∫ z in Bᶜ, ‖κ‖ ^ 2 * a₂ z :=
      setIntegral_nonneg hBc fun z _ => by have := ha₂0 z; positivity
    have hY0 : 0 ≤ ∫ z in Bᶜ, v z := setIntegral_nonneg hBc fun z _ => hv0 z
    have hRS' : 0 < R - S := sub_pos.2 hRS
    have hprod : (∫ z in Bᶜ, ‖κ‖ ^ 2 * a₂ z) * (∫ z in Bᶜ, v z) ≤ (η / 2) ^ 2 := by
      have hsq := Real.sq_sqrt hA0
      have hs0 := Real.sqrt_nonneg A0
      have hR1 : Real.sqrt A0 ≤ (R - S) * (η / 2) := by
        rw [hRdef]
        have : (S + 2 * Real.sqrt A0 / η + 1 - S) * (η / 2) = Real.sqrt A0 + η / 2 := by
          field_simp
          ring
        rw [this]
        linarith
      have hR2 : A0 ≤ (R - S) ^ 2 * (η / 2) ^ 2 := by
        calc A0 = Real.sqrt A0 ^ 2 := hsq.symm
          _ ≤ ((R - S) * (η / 2)) ^ 2 := pow_le_pow_left₀ hs0 hR1 2
          _ = (R - S) ^ 2 * (η / 2) ^ 2 := mul_pow _ _ _
      calc (∫ z in Bᶜ, ‖κ‖ ^ 2 * a₂ z) * (∫ z in Bᶜ, v z)
          ≤ (‖κ‖ ^ 2 * F₂) * (K ^ 2 * volume.real (Metric.closedBall (0 : ℂ) S) *
              (T / (R - S) ^ 2)) := mul_le_mul hT1 hT2 hY0 (by positivity)
        _ = A0 / (R - S) ^ 2 := by rw [hA0def]; ring
        _ ≤ (η / 2) ^ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc ∫ z in Bᶜ, far z ≤ _ := hFle
      _ = ((∫ z in Bᶜ, ‖κ‖ ^ 2 * a₂ z) * (∫ z in Bᶜ, v z)) ^ (1 / 2 : ℝ) :=
          (Real.mul_rpow hX0 hY0).symm
      _ ≤ ((η / 2) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (mul_nonneg hX0 hY0) hprod (by norm_num)
      _ = η / 2 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  -- assembly
  have hDi : Integrable D := ((integrable_indicator_iff hBm).2 hnearε).add
    ((integrable_indicator_iff hBc).2 hFi)
  have hDI : ∫ z, D z = (∫ z in B, (near z + ε)) + ∫ z in Bᶜ, far z := by
    rw [hD, integral_add ((integrable_indicator_iff hBm).2 hnearε)
      ((integrable_indicator_iff hBc).2 hFi), integral_indicator hBm, integral_indicator hBc]
  calc |∫ z, P z| ≤ ∫ z, |P z| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm P
    _ ≤ ∫ z, D z := integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) hDi
        (ae_of_all _ hPD)
    _ ≤ _ := by rw [hDI]; linarith

end MathlibExt.Probability.Martingale.BurkholderConformal
