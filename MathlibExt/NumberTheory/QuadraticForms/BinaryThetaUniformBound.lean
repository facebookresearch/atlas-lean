/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.BinaryTheta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# A uniform bound for the theta function of a binary form

For `z = x + iy` with `|x| ≤ 1/2` and `y ≥ y₀ > 0`, and `t ≥ 1`,
`|Θ_z(t) - 1| ≤ (1 + 2y/κ)² e^{-κ(t - 1)/y}` for a constant `κ > 0` depending only on `y₀`, where
`Θ_z(t) = Σ_{(m, n) ∈ ℤ²} e^{-π t |m + nz|²/y}` is `MetaMathlibExt.binaryTheta`.
`binaryTheta_sub_one_isBigO` gives the decay for each `z` separately; here the constants are
uniform in `z`, and polynomial in `y`.

## Proof

With `c = r(z)²/(2y)` the constant of `le_binaryQuadForm` and `r(z) = min(y, y/|z|)`, Mathlib's
`EisensteinSeries.r_lower_bound_on_verticalStrip` gives `r(z) ≥ ρ := r(1/2 + i y₀) > 0`, so
`π c ≥ κ/y` with `κ = π ρ²/2`. For `(m, n) ≠ 0`, `Q_z(m, n) ≥ c`, so
`e^{-π t Q} ≤ e^{-π (t - 1) c} e^{-π c m²} e^{-π c n²}`, and
`Σ_{m ∈ ℤ} e^{-a m²} ≤ 1 + 2/a` for `a > 0` (here `a = π c`) by comparison with `e^{-a|m|}`.

## Main results

* `MetaMathlibExt.exists_norm_binaryTheta_sub_one_le`.
* `MetaMathlibExt.exists_integral_rpow_mul_norm_binaryTheta_sub_one_le`, the bound integrated
  against `t^{p-1}` over `t > 1`: for each `y₀ > 0` and each `p > 0`, at most `C y^{p+2}` for all
  `z` with `|x| ≤ 1/2` and `y ≥ y₀`, with one constant `C`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex Real

namespace BinaryThetaUniform

-- A Gaussian sum: `Σ_{m ∈ ℤ} e^{-a m²} ≤ 1 + 2/a` for `a > 0`.
lemma tsum_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) :
    ∑' m : ℤ, Real.exp (-a * (m : ℝ) ^ 2) ≤ 1 + 2 / a := by
  set r : ℝ := Real.exp (-a)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    simp only [r]
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_lt_exp.2 (by linarith)
  -- the majorant `e^{-a|m|}`
  let h : ℤ → ℝ := Int.rec (fun n : ℕ => r ^ n) (fun n : ℕ => r ^ (n + 1))
  have hsum : HasSum h ((1 - r)⁻¹ + r * (1 - r)⁻¹) := by
    refine HasSum.int_rec (hasSum_geometric_of_lt_one hr0 hr1) ?_
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
    simpa [pow_succ, mul_comm] using this
  have hle : ∀ m : ℤ, Real.exp (-a * (m : ℝ) ^ 2) ≤ h m := by
    intro m
    rcases m with n | n
    · change Real.exp (-a * ((Int.ofNat n : ℤ) : ℝ) ^ 2) ≤ r ^ n
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, r, ← Real.exp_nat_mul]
      rw [Real.exp_le_exp]
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · nlinarith [(Nat.one_le_cast (α := ℝ)).2 hn]
      nlinarith
    · change Real.exp (-a * ((Int.negSucc n : ℤ) : ℝ) ^ 2) ≤ r ^ (n + 1)
      simp only [Int.cast_negSucc, r, ← Real.exp_nat_mul]
      rw [Real.exp_le_exp]
      push_cast
      have : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      nlinarith
  calc ∑' m : ℤ, Real.exp (-a * (m : ℝ) ^ 2) ≤ ∑' m : ℤ, h m :=
        (summable_exp_neg_mul_sq ha).tsum_le_tsum hle hsum.summable
    _ = (1 - r)⁻¹ + r * (1 - r)⁻¹ := hsum.tsum_eq
    _ ≤ 1 + 2 / a := by
        have h1r : 0 < 1 - r := by linarith
        have hexp : r * (1 + a) ≤ 1 := by
          have h1 := Real.add_one_le_exp a
          calc r * (1 + a) ≤ r * Real.exp a := mul_le_mul_of_nonneg_left (by linarith) hr0
            _ = 1 := by simp only [r]; rw [← Real.exp_add]; simp
        have key : (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) := by
          field_simp
        rw [key, div_le_iff₀ h1r]
        have h2 : 2 * r ≤ 2 / a - 2 * r / a := by
          rw [show 2 / a - 2 * r / a = 2 * (1 - r) / a by ring, le_div_iff₀ ha]
          nlinarith
        have e : (1 + 2 / a) * (1 - r) = 1 - r + (2 / a - 2 * r / a) := by ring
        linarith

end BinaryThetaUniform

open BinaryThetaUniform in
/-- **A uniform bound for `Θ_z - 1`.** For every `y₀ > 0` there is `κ > 0` such that for all
`z = x + iy` with `|x| ≤ 1/2` and `y ≥ y₀`, and all `t ≥ 1`,
`|Θ_z(t) - 1| ≤ (1 + 2y/κ)² e^{-κ (t - 1)/y}`, where `Θ_z` is `binaryTheta z`.

Source: the estimate behind the analytic continuation of the Epstein zeta function by the theta
integral, C. L. Siegel, *Lectures on advanced analytic number theory*, Ch. 1, §5 (p. 41 ff.);
made uniform in `z` with Mathlib's `EisensteinSeries.r_lower_bound_on_verticalStrip`. -/
theorem exists_norm_binaryTheta_sub_one_le {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z : ℂ, 0 < z.im → y₀ ≤ z.im → |z.re| ≤ 1 / 2 → ∀ t : ℝ, 1 ≤ t →
      ‖binaryTheta z t - 1‖ ≤ (1 + 2 * z.im / κ) ^ 2 * Real.exp (-(κ / z.im) * (t - 1)) := by
  set ρ : ℝ := EisensteinSeries.r ⟨⟨1 / 2, y₀⟩, hy₀⟩
  have hρ : 0 < ρ := EisensteinSeries.r_pos _
  refine ⟨π * ρ ^ 2 / 2, by positivity, fun z hz hy hx t ht => ?_⟩
  set y := z.im
  have hy0 : 0 < y := hz
  set c := binaryQuadFormConst z hz
  have hc := binaryQuadFormConst_pos hz
  -- `π c ≥ κ / y`
  have hrz : ρ ≤ EisensteinSeries.r ⟨z, hz⟩ :=
    EisensteinSeries.r_lower_bound_on_verticalStrip ⟨z, hz⟩ hy₀
      ⟨by simpa using hx, by simpa using hy⟩
  have hcκ : π * ρ ^ 2 / 2 / y ≤ π * c := by
    simp only [c, binaryQuadFormConst]
    have : ρ ^ 2 ≤ EisensteinSeries.r ⟨z, hz⟩ ^ 2 := pow_le_pow_left₀ hρ.le hrz 2
    rw [show π * ρ ^ 2 / 2 / y = π * (ρ ^ 2 / (2 * y)) by ring]
    gcongr
  have ht0 : (0 : ℝ) < t := by linarith
  have hsc : Summable fun p : ℤ × ℤ => (Real.exp (-π * t * binaryQuadForm z p) : ℂ) :=
    Complex.summable_ofReal.2 (summable_exp_neg_binaryQuadForm hz ht0)
  have hsplit : binaryTheta z t - 1 = ∑' p : ℤ × ℤ,
      (if p = (0, 0) then 0 else (Real.exp (-π * t * binaryQuadForm z p) : ℂ)) := by
    rw [binaryTheta, hsc.tsum_eq_add_tsum_ite (0, 0)]
    simp [binaryQuadForm]
  set E : ℝ := Real.exp (-(π * ρ ^ 2 / 2 / y) * (t - 1))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  set g : ℤ × ℤ → ℝ := fun p => Real.exp (-(π * 1 * c) * (p.1 : ℝ) ^ 2) *
    Real.exp (-(π * 1 * c) * (p.2 : ℝ) ^ 2)
  have hg : Summable g := summable_exp_bound hz one_pos
  have hbound : ∀ p : ℤ × ℤ,
      ‖(if p = (0, 0) then 0 else (Real.exp (-π * t * binaryQuadForm z p) : ℂ))‖ ≤ E * g p := by
    intro p
    by_cases hp : p = (0, 0)
    · simp only [hp, ↓reduceIte, norm_zero]
      exact mul_nonneg hE (by positivity)
    simp only [hp, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hQc : c ≤ binaryQuadForm z p := by
      have h1 := le_binaryQuadForm hz p
      have h2 := one_le_sq_add_sq hp
      have : c * 1 ≤ c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 hc.le
      simp only [c, binaryQuadFormConst] at this ⊢
      linarith
    have h1 := exp_neg_binaryQuadForm_le hz zero_le_one p
    have hsplit' : Real.exp (-π * t * binaryQuadForm z p) =
        Real.exp (-π * (t - 1) * binaryQuadForm z p) * Real.exp (-π * 1 * binaryQuadForm z p) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit']
    refine mul_le_mul ?_ h1 (Real.exp_pos _).le hE
    simp only [E]
    rw [Real.exp_le_exp]
    have h3 : π * ρ ^ 2 / 2 / y * (t - 1) ≤ π * c * (t - 1) :=
      mul_le_mul_of_nonneg_right hcκ (by linarith)
    have h4 : π * c * (t - 1) ≤ π * binaryQuadForm z p * (t - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQc Real.pi_pos.le) (by linarith)
    nlinarith
  -- the Gaussian product sum
  have hprod : ∑' p : ℤ × ℤ, g p = (∑' m : ℤ, Real.exp (-(π * 1 * c) * (m : ℝ) ^ 2)) ^ 2 := by
    have hπc : 0 < π * 1 * c := by positivity
    rw [sq, (summable_exp_neg_mul_sq hπc).tsum_mul_tsum (summable_exp_neg_mul_sq hπc) hg]
  have hgauss : ∑' m : ℤ, Real.exp (-(π * 1 * c) * (m : ℝ) ^ 2) ≤ 1 + 2 * y / (π * ρ ^ 2 / 2) := by
    refine (tsum_exp_neg_mul_sq_le (by positivity)).trans ?_
    have : 2 / (π * 1 * c) ≤ 2 * y / (π * ρ ^ 2 / 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := hcκ
      rw [div_le_iff₀ hy0] at this
      nlinarith
    linarith
  have hg0 : 0 ≤ ∑' m : ℤ, Real.exp (-(π * 1 * c) * (m : ℝ) ^ 2) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  rw [hsplit]
  calc ‖∑' p : ℤ × ℤ, (if p = (0, 0) then 0 else (Real.exp (-π * t * binaryQuadForm z p) : ℂ))‖
      ≤ ∑' p : ℤ × ℤ, E * g p :=
        (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
          (hg.mul_left E))).trans
          (Summable.tsum_le_tsum hbound (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
            (hg.mul_left E)) (hg.mul_left E))
    _ = E * (∑' m : ℤ, Real.exp (-(π * 1 * c) * (m : ℝ) ^ 2)) ^ 2 := by rw [tsum_mul_left, hprod]
    _ ≤ E * (1 + 2 * y / (π * ρ ^ 2 / 2)) ^ 2 := by gcongr
    _ = (1 + 2 * y / (π * ρ ^ 2 / 2)) ^ 2 * Real.exp (-(π * ρ ^ 2 / 2 / y) * (t - 1)) := by
        rw [mul_comm]

open MeasureTheory Set in
-- The uniform bound integrated against `t^{p - 1}` over `t > 1`: for `p > 0`,
-- `∫_{t > 1} t^{p-1} |Θ_z(t) - 1| dt ≤ C y^{p+2}` for `|x| ≤ 1/2` and `y ≥ y₀ > 0`.
theorem exists_integral_rpow_mul_norm_binaryTheta_sub_one_le {y₀ : ℝ} (hy₀ : 0 < y₀) {p : ℝ}
    (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im → y₀ ≤ z.im → |z.re| ≤ 1 / 2 →
      IntegrableOn (fun t : ℝ => t ^ (p - 1) * ‖binaryTheta z t - 1‖) (Ioi 1) ∧
      ∫ t in Ioi 1, t ^ (p - 1) * ‖binaryTheta z t - 1‖ ≤ C * z.im ^ (p + 2) := by
  obtain ⟨κ, hκ, hθ⟩ := exists_norm_binaryTheta_sub_one_le hy₀
  refine ⟨(1 / y₀ + 2 / κ) ^ 2 * Real.exp (κ / y₀) * (κ ^ p)⁻¹ * Real.Gamma p, by
    have := Real.Gamma_pos_of_pos hp; positivity, fun z hz hy hx => ?_⟩
  set y := z.im
  have hy0 : 0 < y := hz
  set b : ℝ := κ / y
  have hb : 0 < b := by positivity
  set B : ℝ := (1 + 2 * y / κ) ^ 2
  have hB : 0 ≤ B := by positivity
  set g : ℝ → ℝ := fun t => B * Real.exp b * (t ^ (p - 1) * Real.exp (-b * t))
  have hg0 : IntegrableOn g (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p - 1) (b := b)
      (by linarith) one_pos hb
    simp only [Real.rpow_one] at h
    exact h.const_mul _
  have hg1 : IntegrableOn g (Ioi 1) := hg0.mono_set (Ioi_subset_Ioi zero_le_one)
  have hle : ∀ t ∈ Ioi (1 : ℝ), t ^ (p - 1) * ‖binaryTheta z t - 1‖ ≤ g t := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have h := hθ z hz hy hx t ht1
    have hexp : Real.exp (-(κ / y) * (t - 1)) = Real.exp b * Real.exp (-b * t) := by
      rw [← Real.exp_add]; congr 1; simp only [b]; ring
    rw [hexp] at h
    have htp : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg (by linarith) _
    calc t ^ (p - 1) * ‖binaryTheta z t - 1‖
        ≤ t ^ (p - 1) * (B * (Real.exp b * Real.exp (-b * t))) :=
          mul_le_mul_of_nonneg_left h htp
      _ = g t := by simp only [g]; ring
  have hcont : ContinuousOn (fun t : ℝ => t ^ (p - 1) * ‖binaryTheta z t - 1‖) (Ioi 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact fun t ht => (Real.continuousAt_rpow_const _ _ (Or.inl (by
        have : (1 : ℝ) < t := ht; linarith))).continuousWithinAt
    · exact ((continuousOn_binaryTheta hz).mono (Ioi_subset_Ioi zero_le_one)).sub
        continuousOn_const |>.norm
  have hint : IntegrableOn (fun t : ℝ => t ^ (p - 1) * ‖binaryTheta z t - 1‖) (Ioi 1) := by
    refine Integrable.mono' hg1 (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht1 : (0 : ℝ) ≤ t := by have : (1 : ℝ) < t := ht; linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht1 _) (norm_nonneg _))]
    exact hle t ht
  refine ⟨hint, ?_⟩
  have hgnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t ht =>
    mul_nonneg (mul_nonneg hB (Real.exp_pos _).le)
      (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)
  have hval : ∫ t in Ioi 0, g t = B * Real.exp b * ((1 / b) ^ p * Real.Gamma p) := by
    simp only [g]
    rw [integral_const_mul]
    congr 1
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hp hb]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [neg_mul]
  calc ∫ t in Ioi 1, t ^ (p - 1) * ‖binaryTheta z t - 1‖
      ≤ ∫ t in Ioi 1, g t := setIntegral_mono_on hint hg1 measurableSet_Ioi hle
    _ ≤ ∫ t in Ioi 0, g t := by
        refine setIntegral_mono_set hg0 ?_ (Filter.Eventually.of_forall fun x hx =>
          (Ioi_subset_Ioi zero_le_one : Ioi (1 : ℝ) ⊆ Ioi 0) hx)
        exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hgnn)
    _ = B * Real.exp b * ((1 / b) ^ p * Real.Gamma p) := hval
    _ ≤ ((1 / y₀ + 2 / κ) ^ 2 * y ^ 2) * Real.exp (κ / y₀) * ((y ^ p * (κ ^ p)⁻¹) *
          Real.Gamma p) := by
        have hΓ := Real.Gamma_pos_of_pos hp
        have h1 : B ≤ (1 / y₀ + 2 / κ) ^ 2 * y ^ 2 := by
          simp only [B]
          rw [← mul_pow]
          have hyy : 1 ≤ y / y₀ := by rw [le_div_iff₀ hy₀]; linarith
          have : 1 + 2 * y / κ ≤ (1 / y₀ + 2 / κ) * y := by
            have : (1 / y₀ + 2 / κ) * y = y / y₀ + 2 * y / κ := by ring
            linarith
          exact pow_le_pow_left₀ (by positivity) this 2
        have h2 : Real.exp b ≤ Real.exp (κ / y₀) := by
          rw [Real.exp_le_exp]
          exact div_le_div_of_nonneg_left hκ.le hy₀ hy
        have h3 : (1 / b) ^ p = y ^ p * (κ ^ p)⁻¹ := by
          simp only [b, one_div, inv_div]
          rw [Real.div_rpow hy0.le hκ.le, div_eq_mul_inv]
        rw [h3]
        gcongr
    _ = (1 / y₀ + 2 / κ) ^ 2 * Real.exp (κ / y₀) * (κ ^ p)⁻¹ * Real.Gamma p * y ^ (p + 2) := by
        rw [Real.rpow_add hy0, Real.rpow_two]; ring

end MetaMathlibExt
