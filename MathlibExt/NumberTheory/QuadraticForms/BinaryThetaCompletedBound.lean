/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.BinaryThetaUniformBound
public import Mathlib.Analysis.MellinTransform

/-!
# A uniform bound for the completed Epstein zeta function minus its poles

For `w` in the upper half-plane, the entire part `Λ₀` of the completed Epstein zeta function of
`Q_w(m, n) = |m + nw|²/Im w` (the `Λ₀` of `binaryThetaFEPair w`, equal to
`Λ_w(s) + 1/s + 1/(1 - s)`) satisfies `|Λ₀(s)| ≤ C (Im w)^A` for `Im w ≥ y₀ > 0` and
`σ₀ ≤ Re s ≤ σ₁`, with `C` and `A` depending only on `y₀`, `σ₀` and `σ₁`: the bound is uniform
in `Re w` and in `Im s`.

## Proof

`Λ₀(s) = ∫_0^∞ t^{s-1} f(t) dt`, where `f(t) = Θ_w(t) - 1` for `t > 1` and
`f(t) = Θ_w(t) - t^{-1} = t^{-1} (Θ_w(1/t) - 1)` for `t < 1` (`binaryTheta_one_div`). So
`|Λ₀(s)| ≤ ∫_1^∞ t^{σ-1} |Θ_w(t) - 1| dt + ∫_1^∞ t^{-σ} |Θ_w(t) - 1| dt`, by the substitution
`t ↦ 1/t` (Mathlib's `integral_comp_rpow_Ioi`), and both integrals are bounded once
`|Re w| ≤ 1/2` by `BinaryThetaCompleted.exists_integral_le`, which majorises each exponent by
`max q 1` and applies `exists_integral_rpow_mul_norm_binaryTheta_sub_one_le`; `Θ_{w + k} = Θ_w`
for integers `k` reduces to that case.

## Main results

* `MetaMathlibExt.exists_norm_binaryThetaFEPair_Λ₀_le`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex Real MeasureTheory Set

namespace BinaryThetaCompleted

-- `Q_{z + k}(m, n) = Q_z(m + nk, n)` for an integer `k`.
lemma binaryQuadForm_add_intCast (z : ℂ) (k : ℤ) (p : ℤ × ℤ) :
    binaryQuadForm (z + k) p = binaryQuadForm z (p.1 + p.2 * k, p.2) := by
  simp only [binaryQuadForm, add_im, intCast_im, add_zero]
  congr 2
  push_cast
  ring

-- `Θ_{z + k} = Θ_z` for an integer `k`.
lemma binaryTheta_add_intCast (z : ℂ) (k : ℤ) (t : ℝ) :
    binaryTheta (z + k) t = binaryTheta z t := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p => (p.1 + p.2 * k, p.2), fun p => (p.1 - p.2 * k, p.2),
    fun p => by simp, fun p => by simp⟩
  unfold binaryTheta
  simp_rw [binaryQuadForm_add_intCast]
  exact e.tsum_eq (fun p => (Real.exp (-π * t * binaryQuadForm z p) : ℂ))

-- `Λ₀` of `binaryThetaFEPair` is unchanged by `w ↦ w + k`.
lemma Λ₀_add_intCast (z : ℂ) (k : ℤ) (hz : 0 < z.im) (hz' : 0 < (z + k).im) :
    (binaryThetaFEPair (z + k) hz').Λ₀ = (binaryThetaFEPair z hz).Λ₀ := by
  have hf : binaryTheta (z + k) = binaryTheta z := funext (binaryTheta_add_intCast z k)
  unfold WeakFEPair.Λ₀ WeakFEPair.f_modif
  simp only [binaryThetaFEPair, hf]

-- For any `q`, `t^{q-1} |Θ_z(t) - 1|` is integrable on `t > 1`, with integral at most
-- `C y^{max q 1 + 2}`, uniformly for `|x| ≤ 1/2` and `y ≥ y₀ > 0`.
lemma exists_integral_le (y₀ : ℝ) (hy₀ : 0 < y₀) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im → y₀ ≤ z.im → |z.re| ≤ 1 / 2 →
      IntegrableOn (fun t : ℝ => t ^ (q - 1) * ‖binaryTheta z t - 1‖) (Ioi 1) ∧
      ∫ t in Ioi 1, t ^ (q - 1) * ‖binaryTheta z t - 1‖ ≤ C * z.im ^ (max q 1 + 2) := by
  set P := max q 1
  have hP : 0 < P := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨C, hC, h⟩ := exists_integral_rpow_mul_norm_binaryTheta_sub_one_le hy₀ hP
  refine ⟨C, hC, fun z hz hy hx => ?_⟩
  obtain ⟨hint, hle⟩ := h z hz hy hx
  have hpt : ∀ t ∈ Ioi (1 : ℝ), t ^ (q - 1) * ‖binaryTheta z t - 1‖ ≤
      t ^ (P - 1) * ‖binaryTheta z t - 1‖ := fun t ht =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht)
      (by linarith [le_max_left q 1])) (norm_nonneg _)
  have hcont : ContinuousOn (fun t : ℝ => t ^ (q - 1) * ‖binaryTheta z t - 1‖) (Ioi 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact fun t ht => (Real.continuousAt_rpow_const _ _ (Or.inl (by
        have : (1 : ℝ) < t := ht; linarith))).continuousWithinAt
    · exact ((continuousOn_binaryTheta hz).mono (Ioi_subset_Ioi zero_le_one)).sub
        continuousOn_const |>.norm
  have hint' : IntegrableOn (fun t : ℝ => t ^ (q - 1) * ‖binaryTheta z t - 1‖) (Ioi 1) := by
    refine Integrable.mono' hint (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : (0 : ℝ) ≤ t := by have : (1 : ℝ) < t := ht; linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0 _) (norm_nonneg _))]
    exact hpt t ht
  exact ⟨hint', (setIntegral_mono_on hint' hint measurableSet_Ioi hpt).trans hle⟩

-- The Mellin integrand of `Λ₀` in norm, split at `t = 1` and with `t ↦ 1/t` on `0 < t < 1`.
lemma norm_mellin_integrand_eq {z : ℂ} (hz : 0 < z.im) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖((t : ℂ) ^ (s - 1)) • (binaryThetaFEPair z hz).f_modif t‖ =
      (Ioi 1).indicator (fun t : ℝ => t ^ (s.re - 1) * ‖binaryTheta z t - 1‖) t +
        (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • (Ioi 1).indicator
          (fun u : ℝ => u ^ ((1 - s.re) - 1) * ‖binaryTheta z u - 1‖) (t ^ (-1 : ℝ)) := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  simp only [WeakFEPair.f_modif, binaryThetaFEPair, Pi.add_apply, smul_eq_mul, abs_neg, abs_one,
    one_mul, Real.rpow_neg_one, Set.indicator_apply, mem_Ioi, mem_Ioo]
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  · -- `0 < t < 1`
    have hti : 1 < t⁻¹ := one_lt_inv₀ ht |>.2 h1
    simp only [not_lt.2 h1.le, ht, h1, hti, and_self, ↓reduceIte, zero_add]
    have hfe := binaryTheta_one_div z (inv_pos.2 ht) hz
    rw [one_div, inv_inv] at hfe
    have hθ : binaryTheta z t - ((t⁻¹ : ℝ) : ℂ) * 1 =
        ((t⁻¹ : ℝ) : ℂ) * (binaryTheta z t⁻¹ - 1) := by
      rw [hfe]; ring
    have e : t ^ (s.re - 1) * t⁻¹ = t ^ ((-1 : ℝ) - 1) * t⁻¹ ^ (1 - s.re - 1) := by
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_neg_one t, ← Real.rpow_add ht,
        ← Real.rpow_add ht]
      congr 1; ring
    rw [hθ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 ht).le, ← mul_assoc, e,
      mul_assoc]
  · -- `t = 1`
    simp
  · -- `1 < t`
    have hti : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    simp only [h1, not_lt.2 hti.le, not_lt.2 h1.le, and_false, ↓reduceIte, add_zero, mul_zero]

end BinaryThetaCompleted

open BinaryThetaCompleted in
/-- **A uniform bound for the completed Epstein zeta function minus its poles.** For real
`σ₀, σ₁` and `y₀ > 0` there are `C, A ≥ 0` such that for every `w` with `Im w ≥ y₀` and every
`s` with `σ₀ ≤ Re s ≤ σ₁`, `|Λ₀(w, s)| ≤ C (Im w)^A`, where `Λ₀(w, ·)` is the entire part
`(binaryThetaFEPair w hw).Λ₀` of the completed Epstein zeta function of `|m + nw|²/Im w`, equal to
`Λ_w(s) + 1/s + 1/(1 - s)`.

Source: the theta integral that continues the Epstein zeta function, C. L. Siegel, *Lectures on
advanced analytic number theory*, Ch. 1, §5 (p. 41 ff.); the uniform estimate is recomputed. -/
theorem exists_norm_binaryThetaFEPair_Λ₀_le (σ₀ σ₁ : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ (w : ℂ) (hw : 0 < w.im), y₀ ≤ w.im → ∀ s : ℂ, σ₀ ≤ s.re →
      s.re ≤ σ₁ → ‖(binaryThetaFEPair w hw).Λ₀ s‖ ≤ C * w.im ^ A := by
  set P₁ := max σ₁ 1
  set P₂ := max (1 - σ₀) 1
  set A := max P₁ P₂ + 2
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_le y₀ hy₀ σ₁
  obtain ⟨C₂, hC₂, h₂⟩ := exists_integral_le y₀ hy₀ (1 - σ₀)
  refine ⟨C₁ * y₀ ^ (P₁ + 2 - A) + C₂ * y₀ ^ (P₂ + 2 - A), A, by positivity,
    by have : 0 < P₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
       have := le_max_left P₁ P₂; simp only [A]; linarith, fun w hw hy s hs₀ hs₁ => ?_⟩
  -- reduce to `|Re w| ≤ 1/2`
  set k : ℤ := round w.re
  set z : ℂ := w - k
  have hzim : z.im = w.im := by simp [z]
  have hz : 0 < z.im := hzim ▸ hw
  have hzre : |z.re| ≤ 1 / 2 := by simpa [z] using abs_sub_round w.re
  have hwz : w = z + k := by simp [z]
  have hΛ : (binaryThetaFEPair w hw).Λ₀ = (binaryThetaFEPair z hz).Λ₀ := by
    have key : ∀ (u : ℂ) (hu : 0 < u.im), u = z + k →
        (binaryThetaFEPair u hu).Λ₀ = (binaryThetaFEPair z hz).Λ₀ := by
      rintro u hu rfl
      exact Λ₀_add_intCast z k hz hu
    exact key w hw hwz
  rw [hΛ, ← hzim]
  set y := z.im
  have hy' : y₀ ≤ y := hzim ▸ hy
  -- the two integrals
  set σ := s.re
  obtain ⟨hi₁, hb₁⟩ := h₁ z hz hy' hzre
  obtain ⟨hi₂, hb₂⟩ := h₂ z hz hy' hzre
  set F₁ : ℝ → ℝ := fun t => t ^ (σ - 1) * ‖binaryTheta z t - 1‖
  set F₂ : ℝ → ℝ := fun t => t ^ ((1 - σ) - 1) * ‖binaryTheta z t - 1‖
  have hF₁le : ∀ t ∈ Ioi (1 : ℝ), F₁ t ≤ t ^ (σ₁ - 1) * ‖binaryTheta z t - 1‖ := fun t ht =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith))
      (norm_nonneg _)
  have hF₂le : ∀ t ∈ Ioi (1 : ℝ), F₂ t ≤ t ^ ((1 - σ₀) - 1) * ‖binaryTheta z t - 1‖ :=
    fun t ht => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)) (norm_nonneg _)
  obtain ⟨hiF₁, -⟩ := (exists_integral_le y₀ hy₀ σ).choose_spec.2 z hz hy' hzre
  obtain ⟨hiF₂, -⟩ := (exists_integral_le y₀ hy₀ (1 - σ)).choose_spec.2 z hz hy' hzre
  have hI₁ : ∫ t in Ioi 1, F₁ t ≤ C₁ * y ^ (P₁ + 2) :=
    (setIntegral_mono_on hiF₁ hi₁ measurableSet_Ioi hF₁le).trans hb₁
  have hI₂ : ∫ t in Ioi 1, F₂ t ≤ C₂ * y ^ (P₂ + 2) :=
    (setIntegral_mono_on hiF₂ hi₂ measurableSet_Ioi hF₂le).trans hb₂
  -- the Mellin integral
  have hg₁ : IntegrableOn ((Ioi 1).indicator F₁) (Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).2 (hiF₁.mono_set (by
      intro t ht; exact ht)) |>.integrableOn
  have hg₂ : IntegrableOn ((Ioi 1).indicator F₂) (Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hiF₂ |>.integrableOn
  have hg₂' : IntegrableOn (fun t : ℝ => (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) •
      (Ioi 1).indicator F₂ (t ^ (-1 : ℝ))) (Ioi 0) :=
    (integrableOn_Ioi_comp_rpow_iff _ (by norm_num)).2 hg₂
  have hsum : ∫ t : ℝ in Ioi 0, ‖((t : ℂ) ^ (s - 1)) • (binaryThetaFEPair z hz).f_modif t‖ =
      (∫ t in Ioi 1, F₁ t) + ∫ t in Ioi 1, F₂ t := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht =>
        norm_mellin_integrand_eq hz s (mem_Ioi.1 ht),
      integral_add hg₁ hg₂', integral_comp_rpow_Ioi _ (by norm_num : (-1 : ℝ) ≠ 0),
      setIntegral_indicator measurableSet_Ioi, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Ioi_subset_Ioi zero_le_one)]
  have hy0 : 0 < y := hz
  have hpow : ∀ a : ℝ, a ≤ A → y ^ a ≤ y₀ ^ (a - A) * y ^ A := fun a ha => by
    have : y ^ a = y ^ (a - A) * y ^ A := by rw [← Real.rpow_add hy0]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hy₀ hy' (by linarith)) (Real.rpow_nonneg hy0.le _)
  calc ‖(binaryThetaFEPair z hz).Λ₀ s‖
      = ‖∫ t : ℝ in Ioi 0, ((t : ℂ) ^ (s - 1)) • (binaryThetaFEPair z hz).f_modif t‖ := rfl
    _ ≤ ∫ t : ℝ in Ioi 0, ‖((t : ℂ) ^ (s - 1)) • (binaryThetaFEPair z hz).f_modif t‖ :=
        norm_integral_le_integral_norm _
    _ = (∫ t in Ioi 1, F₁ t) + ∫ t in Ioi 1, F₂ t := hsum
    _ ≤ C₁ * y ^ (P₁ + 2) + C₂ * y ^ (P₂ + 2) := add_le_add hI₁ hI₂
    _ ≤ C₁ * (y₀ ^ (P₁ + 2 - A) * y ^ A) + C₂ * (y₀ ^ (P₂ + 2 - A) * y ^ A) := by
        gcongr
        · exact hpow _ (by simp only [A]; linarith [le_max_left P₁ P₂])
        · exact hpow _ (by simp only [A]; linarith [le_max_right P₁ P₂])
    _ = (C₁ * y₀ ^ (P₁ + 2 - A) + C₂ * y₀ ^ (P₂ + 2 - A)) * y ^ A := by ring

end MetaMathlibExt
