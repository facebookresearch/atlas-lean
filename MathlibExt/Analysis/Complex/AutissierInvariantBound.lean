/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.AutissierInvariant
public import MathlibExt.Analysis.Complex.ThetaNormJensen
public import MathlibExt.LinearAlgebra.Matrix.PosDef.PeriodizedGaussianMeanLog

/-!
# A lower bound for Autissier's invariant of a period matrix

Let `g ≥ 1`, let `τ` be in the Siegel upper half space `𝔖_g`, `Y = Im τ`, and `I(τ)` Autissier's
invariant (`Siegel.autissierInvariant`). Let `λ₁(Y⁻¹)` be the first minimum of `ℤ^g` for the norm
of `Y⁻¹` and `λ = min(λ₁(Y⁻¹), √(π/(3g)))`. This module proves
`Siegel.le_two_mul_autissierInvariant`:
`2 I(τ) ≥ π/(6λ²) + g log λ + (g/2) log(3g/(πe))`, in `EReal`.

## Proof

Let `Q = [0, 1)^g` and `F = [0, 1]^g`. On `Q × Q` let `ℓ(p, q) = log |F_τ(τ p + q)|` for the
normalized theta function `F_τ` (`Siegel.normalizedTheta`) and `L(y, x) = log ‖s‖²(x + τ y)`, both
with values in `[-∞, +∞)`. Then `I(τ) = ∫ ℓ⁻ - ∫ ℓ⁺`
(`Siegel.autissierInvariant_eq_neg_integral_log_normalizedTheta`) with `∫ ℓ⁺ < ∞`
(`Siegel.integral_log_enorm_normalizedTheta_nonpos`), and `L = 2ℓ - (g/2) log 2`, as
`‖s‖² = 2^{-g/2} |F_τ|²`. As `Q × Q` has measure `1`, this gives
`∫ L⁺ + 2 ∫ ℓ⁻ + c⁻ = ∫ L⁻ + 2 ∫ ℓ⁺ + c⁺` for `c = -(g/2) log 2`, and `∫ L⁺ < ∞` as
`L⁺ ≤ ‖s‖²`. Tonelli's theorem writes `∫ L⁺` and `∫ L⁻` as integrals over `y ∈ Q` of integrals
over `F`, equal to `Q` up to a null set. For each `y`, Jensen's inequality and Parseval's formula
(`Siegel.integral_log_thetaNorm_sq_add_mulVec_le`) bound the difference of the inner integrals by
`log f_Y(2; y)`, a continuous function of `y` on `F`, and integrating over `y` gives
`∫ L⁺ - ∫ L⁻ ≤ ∫_F log f_Y(2; y) dy`. Autissier's Proposition 2.4
(`Matrix.PosDef.integral_log_periodizedGaussian_two_le`) and
`log(6g/(πe)) = log 2 + log(3g/(πe))` conclude. If `∫ ℓ⁻ = +∞`, then `I(τ) = +∞`.

Source: P. Autissier, *Un lemme matriciel effectif*, read in arXiv:1104.5644v1, §3.2, pp. 5–6.
-/

open Complex Matrix MeasureTheory
open scoped Real

namespace Siegel

variable {g : ℕ}

/- For `a, b ∈ [0, +∞]` with `a < ∞` and a real `c`: if `a - b ≤ c` in `EReal`, then
`a + c⁻ ≤ b + c⁺`. -/
private lemma add_ofReal_neg_le_add_ofReal {a b : ENNReal} (ha : a ≠ ⊤) {c : ℝ}
    (h : (a : EReal) - b ≤ c) : a + ENNReal.ofReal (-c) ≤ b + ENNReal.ofReal c := by
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at h
  refine (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨ha, ENNReal.ofReal_ne_top⟩)
    (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩)).1 ?_
  rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_add hb ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  have := max_zero_sub_max_neg_zero_eq_self c
  linarith

/- The shift identity in `[0, ∞]`: for `x ∈ [-∞, +∞]` and a real `a`,
`(x + a)⁺ + x⁻ + a⁻ = (x + a)⁻ + x⁺ + a⁺`. -/
private lemma toENNReal_add_coe_add (x : EReal) (a : ℝ) :
    (x + a).toENNReal + (-x).toENNReal + ENNReal.ofReal (-a) =
      (-(x + a)).toENNReal + x.toENNReal + ENNReal.ofReal a := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg]
    simp only [EReal.real_coe_toENNReal]
    refine (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).1 ?_
    simp only [ENNReal.toReal_add, ne_eq, ENNReal.add_ne_top, ENNReal.ofReal_ne_top,
      not_false_eq_true, and_self, ENNReal.toReal_ofReal']
    have h1 := max_zero_sub_max_neg_zero_eq_self (r + a)
    have h2 := max_zero_sub_max_neg_zero_eq_self r
    have h3 := max_zero_sub_max_neg_zero_eq_self a
    rw [neg_add] at *
    linarith

/- For `u ≥ 0`: `max(log u, 0) ≤ u`, with `log 0 = -∞`. -/
private lemma toENNReal_log_ofReal_le_ofReal {u : ℝ} (hu : 0 ≤ u) :
    (ENNReal.log (ENNReal.ofReal u)).toENNReal ≤ ENNReal.ofReal u := by
  rcases hu.eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.toENNReal_bot]
  · rw [ENNReal.log_ofReal_of_pos hpos, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_le_ofReal ((Real.log_le_sub_one_of_pos hpos).trans (by linarith))

/-- **Lower bound for Autissier's invariant of a period matrix.** Let `g ≥ 1`, let `τ` be a
point of the Siegel upper half space `𝔖_g` (`Siegel.upperHalfSpace`), `Y = Im τ`, and `I(τ)`
Autissier's invariant (`Siegel.autissierInvariant`), with values in `(-∞, +∞]`. Let
`λ₁(Y⁻¹) = min_{m ∈ ℤ^g ∖ {0}} √(ᵗm Y⁻¹ m)` be the first minimum of `ℤ^g` for the norm of `Y⁻¹`,
the square root of `Matrix.PosDef.succMin` of `Y⁻¹` at the index `0` (for the positive
definiteness `hYi` of `Y⁻¹`), and put `λ = min(λ₁(Y⁻¹), √(π/(3g)))`. Then, in `EReal`,

$$2 I(\tau) \ge \frac{\pi}{6 \lambda^2} + g \log \lambda + \frac{g}{2} \log \frac{3g}{\pi e}.$$

**Proof sketch.** `½ log ∫ ‖s‖² = -(g/4) log 2` (`Siegel.integral_thetaNorm_sq_mulVec_add`).
Integrating over `y ∈ [0, 1)^g` the bound of `Siegel.integral_log_thetaNorm_sq_add_mulVec_le`
(Jensen's inequality and Parseval's formula) gives `2 ∫ log ‖s‖ ≤ ∫_F log f_Y(2; y) dy`, so
`2 I(τ) ≥ -(g/2) log 2 - ∫_F log f_Y(2; y) dy`, and
`Matrix.PosDef.integral_log_periodizedGaussian_two_le` (Autissier's Proposition 2.4) concludes.

Source: P. Autissier, *Un lemme matriciel effectif*, read in arXiv:1104.5644v1, §3.2, p. 5 (the
normalization `log ∫ ‖s‖² dν₁ = -(g/2) log 2`) and p. 6 (the bound for `2I(A; L)`, with `λ`).
Autissier takes the period matrix in Siegel's fundamental domain; the computation uses only
`τ ∈ 𝔖_g`, and the statement for every `τ ∈ 𝔖_g` is derived here. No source cited here states
this step. -/
public theorem le_two_mul_autissierInvariant [NeZero g] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (hYi : (τ.map im)⁻¹.PosDef) :
    ((π / (6 * (min √(hYi.succMin 0) √(π / (3 * g))) ^ 2) +
        g * Real.log (min √(hYi.succMin 0) √(π / (3 * g))) +
        g / 2 * Real.log (3 * g / (π * Real.exp 1)) : ℝ) : EReal) ≤
      2 * autissierInvariant τ := by
  have hg : 0 < g := Nat.pos_of_neZero g
  have hgR : (0 : ℝ) < g := Nat.cast_pos.2 hg
  set lam := min √(hYi.succMin 0) √(π / (3 * g))
  set f : (Fin g → ℝ) → ℝ := fun y ↦ Real.log (hτ.2.periodizedGaussian 2 y)
  -- Autissier's Proposition 2.4, and `log (6g/(πe)) = log 2 + log (3g/(πe))`.
  have hPG : ∫ y in Set.Icc (0 : Fin g → ℝ) 1, f y ≤
      -π / (6 * lam ^ 2) - g * Real.log lam - g / 2 * Real.log (6 * g / (π * Real.exp 1)) := by
    have h := hτ.2.integral_log_periodizedGaussian_two_le hg
    rw [show (⟨0, hg⟩ : Fin g) = 0 from Fin.ext (by simp)] at h
    exact h
  have hlog : Real.log (6 * g / (π * Real.exp 1)) =
      Real.log 2 + Real.log (3 * g / (π * Real.exp 1)) := by
    rw [show 6 * (g : ℝ) / (π * Real.exp 1) = 2 * (3 * g / (π * Real.exp 1)) by ring,
      Real.log_mul two_ne_zero
        (div_pos (mul_pos three_pos hgR) (mul_pos Real.pi_pos (Real.exp_pos 1))).ne']
  -- The inputs from `main`, before the abbreviations.
  have hI := autissierInvariant_eq_neg_integral_log_normalizedTheta hτ
  have hPF := (integral_log_enorm_normalizedTheta_nonpos hτ).2.1
  have hsq := integral_thetaNorm_sq_mulVec_add hτ
  have hsqint : IntegrableOn (fun pq : (Fin g → ℝ) × (Fin g → ℝ) ↦
      thetaNorm τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2) ^ 2)
      ((Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1)) :=
    Integrable.of_integral_ne_zero (by rw [hsq]; positivity)
  have hJP := integral_log_thetaNorm_sq_add_mulVec_le hτ
  have hθcont : Continuous fun pq : (Fin g → ℝ) × (Fin g → ℝ) ↦
      thetaNorm τ (ofReal ∘ pq.2 + τ *ᵥ (ofReal ∘ pq.1)) ^ 2 := by
    simp_rw [thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta hτ,
      add_comm (ofReal ∘ _) (τ *ᵥ _)]
    exact continuous_const.mul ((continuous_normalizedTheta_mulVec_add hτ).norm.pow 2)
  set Q : Set (Fin g → ℝ) := Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1 with hQ
  set ℓ : (Fin g → ℝ) × (Fin g → ℝ) → EReal := fun pq ↦
    ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ
  set L : (Fin g → ℝ) × (Fin g → ℝ) → EReal := fun pq ↦
    ENNReal.log (ENNReal.ofReal (thetaNorm τ (ofReal ∘ pq.2 + τ *ᵥ (ofReal ∘ pq.1)) ^ 2))
  set P := ∫⁻ pq in Q ×ˢ Q, (ℓ pq).toENNReal
  set N := ∫⁻ pq in Q ×ˢ Q, (-ℓ pq).toENNReal
  set PL := ∫⁻ pq in Q ×ˢ Q, (L pq).toENNReal with hPL
  set NL := ∫⁻ pq in Q ×ˢ Q, (-L pq).toENNReal with hNL
  set c : ℝ := -(g : ℝ) / 2 * Real.log 2 with hc
  have hI' : autissierInvariant τ = (N : EReal) - P := hI
  have hPF' : P < ⊤ := hPF
  -- `L = c + 2ℓ`, as `‖s‖² = 2^{-g/2} |F_τ|²`.
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(g : ℝ) / 2) := by positivity
  have hLsplit : ∀ pq : (Fin g → ℝ) × (Fin g → ℝ), L pq = (c : EReal) + 2 * ℓ pq := by
    intro pq
    change ENNReal.log (ENNReal.ofReal (thetaNorm τ (ofReal ∘ pq.2 + τ *ᵥ (ofReal ∘ pq.1)) ^ 2)) =
      (c : EReal) + 2 * ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ
    rw [thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta hτ, add_comm (ofReal ∘ pq.2),
      ENNReal.ofReal_mul h2pos.le, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos h2pos,
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.log_pow, ofReal_norm, Real.log_rpow two_pos,
      Nat.cast_ofNat]
  have hℓmeas : Measurable ℓ :=
    ENNReal.log_monotone.measurable.comp
      (continuous_normalizedTheta_mulVec_add hτ).eNorm.measurable
  have hLmeas : Measurable L :=
    ENNReal.log_monotone.measurable.comp (ENNReal.measurable_ofReal.comp hθcont.measurable)
  have hmP : Measurable fun pq ↦ (ℓ pq).toENNReal := measurable_ereal_toENNReal.comp hℓmeas
  have hmN : Measurable fun pq ↦ (-ℓ pq).toENNReal :=
    measurable_ereal_toENNReal.comp hℓmeas.neg
  have hmLp : Measurable fun pq ↦ (L pq).toENNReal := measurable_ereal_toENNReal.comp hLmeas
  have hmLn : Measurable fun pq ↦ (-L pq).toENNReal :=
    measurable_ereal_toENNReal.comp hLmeas.neg
  -- `∫ L⁺ + 2 ∫ ℓ⁻ + c⁻ = ∫ L⁻ + 2 ∫ ℓ⁺ + c⁺`, and `∫ L⁺ < ∞`.
  have h2top : (2 : EReal).toENNReal = 2 := by
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, EReal.real_coe_toENNReal,
      ENNReal.ofReal_ofNat]
  have hpw : ∀ pq, (L pq).toENNReal + 2 * (-ℓ pq).toENNReal + ENNReal.ofReal (-c) =
      (-L pq).toENNReal + 2 * (ℓ pq).toENNReal + ENNReal.ofReal c := fun pq ↦ by
    have h := toENNReal_add_coe_add (2 * ℓ pq) c
    rw [← mul_neg, EReal.toENNReal_mul (by norm_num : (0 : EReal) ≤ 2),
      EReal.toENNReal_mul (by norm_num : (0 : EReal) ≤ 2), h2top, add_comm (2 * ℓ pq)] at h
    rw [hLsplit]
    exact h
  have hvol : volume (Q ×ˢ Q) = 1 := by
    rw [hQ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico]
    simp
  have hshift : PL + 2 * N + ENNReal.ofReal (-c) = NL + 2 * P + ENNReal.ofReal c := by
    have h := lintegral_congr (μ := volume.restrict (Q ×ˢ Q)) hpw
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
      lintegral_add_left hmLp, lintegral_add_left hmLn, lintegral_const_mul _ hmN,
      lintegral_const_mul _ hmP, setLIntegral_const, setLIntegral_const, hvol, mul_one,
      mul_one] at h
    exact h
  have hPLfin : PL < ⊤ :=
    (lintegral_mono fun pq ↦ (toENNReal_log_ofReal_le_ofReal (sq_nonneg _)).trans_eq
      (by rw [add_comm])).trans_lt hsqint.lintegral_lt_top
  -- Tonelli over `Q × Q`, with the inner cube `Q` replaced by `F = [0, 1]^g`.
  have hcube : Q =ᵐ[volume] Set.Icc (0 : Fin g → ℝ) 1 := Measure.univ_pi_Ico_ae_eq_Icc
  have hTon : ∀ G : (Fin g → ℝ) × (Fin g → ℝ) → ENNReal, Measurable G →
      ∫⁻ pq in Q ×ˢ Q, G pq = ∫⁻ y in Q, ∫⁻ x in Set.Icc (0 : Fin g → ℝ) 1, G (y, x) := by
    intro G hG
    rw [Measure.volume_eq_prod, setLIntegral_prod G hG.aemeasurable]
    exact lintegral_congr fun y ↦ setLIntegral_congr hcube
  -- Jensen and Parseval on each fibre, integrated over `y ∈ Q`.
  have hfint : IntegrableOn f (Set.Icc (0 : Fin g → ℝ) 1) :=
    ((hτ.2.continuousOn_periodizedGaussian two_pos).log fun y _ ↦
      (hτ.2.periodizedGaussian_pos two_pos y).ne').integrableOn_compact isCompact_Icc
  have hfQ : IntegrableOn f Q := hfint.congr_set_ae hcube
  have hmf : AEMeasurable (fun y ↦ ENNReal.ofReal (f y)) (volume.restrict Q) :=
    hfQ.aemeasurable.ennreal_ofReal
  have hmf' : AEMeasurable (fun y ↦ ENNReal.ofReal (-f y)) (volume.restrict Q) :=
    hfQ.neg.aemeasurable.ennreal_ofReal
  have hsum : PL + ∫⁻ y in Q, ENNReal.ofReal (-f y) ≤ NL + ∫⁻ y in Q, ENNReal.ofReal (f y) := by
    rw [hPL, hNL, hTon _ hmLp, hTon _ hmLn, ← lintegral_add_right' _ hmf',
      ← lintegral_add_right' _ hmf]
    exact lintegral_mono fun y ↦ add_ofReal_neg_le_add_ofReal (hJP y).2.1.ne (hJP y).2.2
  have hfQint : ∫ y in Q, f y = ∫ y in Set.Icc (0 : Fin g → ℝ) 1, f y :=
    setIntegral_congr_set hcube
  have hpn := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfQ
  have hPf : ∫⁻ y in Q, ENNReal.ofReal (f y) < ⊤ := hfQ.lintegral_lt_top
  have hNf : ∫⁻ y in Q, ENNReal.ofReal (-f y) < ⊤ := hfQ.neg.lintegral_lt_top
  -- Conclude in `[-∞, +∞]`.
  rw [hI']
  rcases eq_or_ne N ⊤ with hNt | hNt
  · rw [hNt, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hPF'.ne, EReal.top_sub_coe,
      EReal.mul_top_of_pos (by norm_num)]
    exact le_top
  · have h2N : 2 * N ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hNt
    have h2P : 2 * P ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hPF'.ne
    have hNLt : NL ≠ ⊤ := by
      intro h
      rw [h, top_add, top_add] at hshift
      exact (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hPLfin.ne, h2N⟩,
        ENNReal.ofReal_ne_top⟩) hshift
    have hs := congrArg ENNReal.toReal hshift
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hPLfin.ne, h2N⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hPLfin.ne h2N,
      ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hNLt, h2P⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hNLt h2P, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at hs
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hNLt, hPf.ne⟩) hsum
    rw [ENNReal.toReal_add hPLfin.ne hNf.ne, ENNReal.toReal_add hNLt hPf.ne] at hr
    have hmax := max_zero_sub_max_neg_zero_eq_self c
    rw [← EReal.coe_ennreal_toReal hNt, ← EReal.coe_ennreal_toReal hPF'.ne, ← EReal.coe_sub,
      show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    rw [hlog, neg_div] at hPG
    have key : PL.toReal - NL.toReal ≤ ∫ y in Set.Icc (0 : Fin g → ℝ) 1, f y := by
      linarith
    linarith

end Siegel
