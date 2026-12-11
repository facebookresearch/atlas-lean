/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.NormalizedThetaJensen
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# From the truncated theta integrals to the integral of `log |F_τ|`

Let `τ_1, …, τ_s` be in the Siegel upper half space `𝔖_g`, with normalized theta functions
`F_l = F_{τ_l}` (`Siegel.normalizedTheta`), and for `X ∈ ℝ` let
`f_{X, l}(p, q) = max(-X, log |F_l(τ_l p + q)|) = log max(e^{-X}, |F_l(τ_l p + q)|)` be the
logarithm truncated from below at `-X`. If a real number `a` satisfies

`a ≤ (1 / s) ∑_l ∫ f_{X, l}(p, q) dp dq`

for every natural number `X`, the integrals being over the torus `(ℝ^g / ℤ^g)²`, then

`a ≤ (1 / s) ∑_l ∫ log |F_l(τ_l p + q)| dp dq`,

each integral on the right being defined in `[-∞, +∞)`
(`Siegel.le_average_integral_log_enorm_normalizedTheta_of_forall_le`). This is the passage to the
limit `X → ∞` in the proof of Bost's theta integral inequality, in Gaudron and Rémond's write-up.

As in `Siegel.integral_log_enorm_normalizedTheta_nonpos`, the torus is represented by the cube
`[0, 1)^g × [0, 1)^g`, the logarithm is `ℓ_l = ENNReal.log ‖F_l(τ_l p + q)‖ₑ` with values in
`EReal` and `log 0 = ⊥`, and the integral of `ℓ_l` is `∫ ℓ_l⁺ - ∫ ℓ_l⁻` in `EReal`, with
`ℓ⁺ = ℓ.toENNReal` and `ℓ⁻ = (-ℓ).toENNReal`; `∫ ℓ_l⁺` is finite.

## Proof

For `X ≥ 0`, the positive part of `f_{X, l}` is `ℓ_l⁺`, and its negative part
`min(X, ℓ_l⁻)` increases with `X` to `ℓ_l⁻`; so `∫ f_{X, l} = ∫ ℓ_l⁺ - ∫ f_{X, l}⁻`, and by the
monotone convergence theorem `∫ f_{X, l}⁻` increases to `∫ ℓ_l⁻` as `X → ∞` through the integers.
(Gaudron and Rémond apply the theorem to the increasing nonnegative functions `f_0 - f_X`; the
negative parts give the same limit.) The hypothesis bounds each `∫ f_{X, l}⁻` by
`∑_k ∫ ℓ_k⁺ - s a`, independently of `X`, so every `∫ ℓ_l⁻` is finite, and the inequality passes
to the limit.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Théorème 8.1, pp. 399–400 (the limit `X → ∞` by
monotone convergence).
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter Topology
open scoped ENNReal

namespace Siegel

variable {g : ℕ}

/- For `t ≥ 0` and `X ≥ 0`: the positive part of `log max(e^{-X}, t)` is `max(log t, 0)`, with
`log 0 = -∞`. -/
private lemma ofReal_log_max_exp_neg (X t : ℝ) (hX : 0 ≤ X) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.log (max (Real.exp (-X)) t)) =
      (ENNReal.log (ENNReal.ofReal t)).toENNReal := by
  rcases ht.eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.toENNReal_bot,
      max_eq_left (Real.exp_pos _).le, Real.log_exp]
    exact ENNReal.ofReal_of_nonpos (by linarith)
  · rw [ENNReal.log_ofReal_of_pos hpos, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
      EReal.toReal_coe]
    rcases le_total (Real.exp (-X)) t with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Real.log_exp, ENNReal.ofReal_of_nonpos (by linarith),
        ENNReal.ofReal_of_nonpos]
      have hl := Real.log_le_log hpos h
      rw [Real.log_exp] at hl
      linarith

/- For `t ≥ 0`, the negative part of `log max(e^{-X}, t)` increases with `X`. -/
private lemma monotone_ofReal_neg_log_max_exp_neg (t : ℝ) :
    Monotone fun X : ℕ ↦ ENNReal.ofReal (-Real.log (max (Real.exp (-(X : ℝ))) t)) := by
  intro X Y hXY
  refine ENNReal.ofReal_le_ofReal (neg_le_neg ?_)
  refine Real.log_le_log (lt_max_of_lt_left (Real.exp_pos _)) (max_le_max_right _ ?_)
  exact Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast hXY))

/- For `t ≥ 0`, the negative parts of `log max(e^{-X}, t)` increase to `max(-log t, 0)`, with
`-log 0 = +∞`. -/
private lemma iSup_ofReal_neg_log_max_exp_neg (t : ℝ) (ht : 0 ≤ t) :
    ⨆ X : ℕ, ENNReal.ofReal (-Real.log (max (Real.exp (-(X : ℝ))) t)) =
      (-ENNReal.log (ENNReal.ofReal t)).toENNReal := by
  rcases ht.eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]
    simp_rw [max_eq_left (Real.exp_pos _).le, Real.log_exp, neg_neg, ENNReal.ofReal_natCast]
    exact ENNReal.iSup_natCast
  · rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_neg,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    refine le_antisymm (iSup_le fun X ↦ ENNReal.ofReal_le_ofReal (neg_le_neg ?_)) ?_
    · exact Real.log_le_log hpos (le_max_right _ _)
    · refine le_iSup_of_le ⌈-Real.log t⌉₊ (le_of_eq ?_)
      rw [max_eq_right]
      rw [← Real.exp_log hpos, Real.exp_le_exp, Real.log_exp]
      linarith [Nat.le_ceil (-Real.log t)]

/- On the cube `[0, 1)^g × [0, 1)^g`, for a natural number `X`: the truncated logarithm
`f_X = log max(e^{-X}, |F_τ|)` is integrable, its integral is `∫ ℓ⁺ - ∫ f_X⁻` with `ℓ⁺` the
positive part of `log |F_τ|`, and `∫ f_X⁻` increases to `∫ ℓ⁻` as `X → ∞`. -/
private lemma integral_truncLog_normalizedTheta {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) :
    (∀ X : ℕ, ∫ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        Real.log (max (Real.exp (-(X : ℝ)))
          ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖) =
      (∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        (ENNReal.log
          ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal).toReal -
      (∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        ENNReal.ofReal (-Real.log (max (Real.exp (-(X : ℝ)))
          ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖))).toReal) ∧
    Tendsto (fun X : ℕ ↦ ∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        ENNReal.ofReal (-Real.log (max (Real.exp (-(X : ℝ)))
          ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖))) atTop
      (𝓝 (∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        (-ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal)) ∧
    ∀ X : ℕ, ∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        ENNReal.ofReal (-Real.log (max (Real.exp (-(X : ℝ)))
          ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖)) < ⊤ := by
  set S : Set ((Fin g → ℝ) × (Fin g → ℝ)) :=
    (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) with hS
  set t : (Fin g → ℝ) × (Fin g → ℝ) → ℝ :=
    fun pq ↦ ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ with ht
  have htc : Continuous t := (continuous_normalizedTheta_mulVec_add hτ).norm
  have hvol : volume S = 1 := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico]
    simp
  have hfin : IsFiniteMeasure (volume.restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, hvol]
    exact ENNReal.one_lt_top
  obtain ⟨C, hC⟩ := exists_log_enorm_normalizedTheta_mulVec_add_le hτ
  have htC : ∀ pq, t pq ≤ Real.exp C := by
    intro pq
    rcases (norm_nonneg (normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2))).eq_or_lt
      with h0 | hpos
    · change ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ ≤ Real.exp C
      rw [← h0]
      exact (Real.exp_pos C).le
    · have h := hC pq.1 pq.2
      rw [← ofReal_norm, ENNReal.log_ofReal_of_pos hpos, EReal.coe_le_coe_iff] at h
      exact (Real.log_le_iff_le_exp hpos).1 h
  have hpos : ∀ (X : ℝ) pq, 0 < max (Real.exp (-X)) (t pq) :=
    fun X pq ↦ lt_max_of_lt_left (Real.exp_pos _)
  have hfc : ∀ X : ℝ, Continuous fun pq ↦ Real.log (max (Real.exp (-X)) (t pq)) :=
    fun X ↦ (continuous_const.max htc).log fun pq ↦ (hpos X pq).ne'
  have hint : ∀ X : ℕ, IntegrableOn (fun pq ↦ Real.log (max (Real.exp (-(X : ℝ))) (t pq))) S := by
    intro X
    refine Integrable.of_bound (hfc X).aestronglyMeasurable (X + |C|) (Eventually.of_forall ?_)
    intro pq
    have hlow : -(X : ℝ) ≤ Real.log (max (Real.exp (-(X : ℝ))) (t pq)) := by
      have hl := Real.log_le_log (Real.exp_pos (-(X : ℝ)))
        (le_max_left (Real.exp (-(X : ℝ))) (t pq))
      rwa [Real.log_exp] at hl
    have hup : Real.log (max (Real.exp (-(X : ℝ))) (t pq)) ≤ |C| := by
      rw [Real.log_le_iff_le_exp (hpos _ pq)]
      refine max_le ((Real.exp_le_exp.2 ?_)) ((htC pq).trans (Real.exp_le_exp.2 (le_abs_self C)))
      linarith [abs_nonneg C, (Nat.cast_nonneg X : (0 : ℝ) ≤ X)]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_nonneg C]
  refine ⟨fun X ↦ ?_, ?_, fun X ↦ (hint X).neg.lintegral_lt_top⟩
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint X)]
    congr 2
    refine lintegral_congr fun pq ↦ ?_
    rw [← ofReal_norm]
    exact ofReal_log_max_exp_neg _ _ (Nat.cast_nonneg X) (norm_nonneg _)
  · have hmeas : ∀ X : ℕ, Measurable fun pq ↦
        ENNReal.ofReal (-Real.log (max (Real.exp (-(X : ℝ))) (t pq))) :=
      fun X ↦ ((hfc X).neg.measurable).ennreal_ofReal
    have hmono : Monotone fun (X : ℕ) pq ↦
        ENNReal.ofReal (-Real.log (max (Real.exp (-(X : ℝ))) (t pq))) :=
      fun X Y hXY pq ↦ monotone_ofReal_neg_log_max_exp_neg (t pq) hXY
    have hlim : ∫⁻ pq in S,
        (-ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal =
        ⨆ X : ℕ, ∫⁻ pq in S, ENNReal.ofReal (-Real.log (max (Real.exp (-(X : ℝ))) (t pq))) := by
      rw [← lintegral_iSup hmeas hmono]
      refine lintegral_congr fun pq ↦ ?_
      rw [← ofReal_norm]
      exact (iSup_ofReal_neg_log_max_exp_neg _ (norm_nonneg _)).symm
    rw [hlim]
    exact tendsto_atTop_iSup fun X Y hXY ↦ lintegral_mono fun pq ↦ hmono hXY pq

/-- **The truncated theta integrals bound the integral of $\log |F_\tau|$.** Let
$\tau_l \in \mathfrak S_g$ for $l$ in a finite set of $s$ elements, $F_l$ the normalized theta
function of $\tau_l$, and $\ell_l(p, q) = \log |F_l(\tau_l p + q)|$, with values in
$[-\infty, +\infty)$ (`ENNReal.log`, $\log 0 = -\infty$). If $a \in \mathbb R$ satisfies, for every
natural number $X$, $a \le (1 / s) \sum_l \int \log \max(e^{-X}, |F_l(\tau_l p + q)|) \,dp\,dq$, the
integrals over the cube $[0, 1)^g \times [0, 1)^g$ that represents the torus
$(\mathbb R^g / \mathbb Z^g)^2$, then $a \le (1 / s) \sum_l (\int \ell_l^+ - \int \ell_l^-)$ in
`EReal`: the average of the integrals of $\ell_l$, each defined in $[-\infty, +\infty)$.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Théorème 8.1, pp. 399–400. -/
public theorem le_average_integral_log_enorm_normalizedTheta_of_forall_le {ι : Type*}
    [Fintype ι] {τ : ι → Matrix (Fin g) (Fin g) ℂ} (hτ : ∀ l, τ l ∈ upperHalfSpace g) (a : ℝ)
    (h : ∀ X : ℕ, a ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ l,
      ∫ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        Real.log (max (Real.exp (-(X : ℝ)))
          ‖normalizedTheta (τ l) (τ l *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖)) :
    (a : EReal) ≤ (((Fintype.card ι : ℝ)⁻¹ : ℝ) : EReal) * ∑ l,
      (((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
          (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
          (ENNReal.log ‖normalizedTheta (τ l) (τ l *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal
          : ℝ≥0∞) : EReal) -
        ((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
          (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
          (-ENNReal.log ‖normalizedTheta (τ l) (τ l *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal
          : ℝ≥0∞) : EReal)) := by
  set S : Set ((Fin g → ℝ) × (Fin g → ℝ)) :=
    (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) with hS
  set P : ι → ℝ≥0∞ := fun l ↦ ∫⁻ pq in S,
    (ENNReal.log ‖normalizedTheta (τ l) (τ l *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal
    with hP
  set B : ι → ℝ≥0∞ := fun l ↦ ∫⁻ pq in S,
    (-ENNReal.log ‖normalizedTheta (τ l) (τ l *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal
    with hB
  set BX : ℕ → ι → ℝ≥0∞ := fun X l ↦ ∫⁻ pq in S,
    ENNReal.ofReal (-Real.log (max (Real.exp (-(X : ℝ)))
      ‖normalizedTheta (τ l) (τ l *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖)) with hBX
  have hPtop : ∀ l, P l ≠ ⊤ := fun l ↦ (integral_log_enorm_normalizedTheta_nonpos (hτ l)).2.1.ne
  have hlim : ∀ l, Tendsto (fun X ↦ BX X l) atTop (𝓝 (B l)) :=
    fun l ↦ (integral_truncLog_normalizedTheta (hτ l)).2.1
  set c : ℝ := (Fintype.card ι : ℝ)⁻¹ with hc
  have h' : ∀ X : ℕ, a ≤ c * ∑ l, ((P l).toReal - (BX X l).toReal) := by
    intro X
    refine (h X).trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ (integral_truncLog_normalizedTheta (hτ l)).1 X
  have hsum : ∀ r : ι → ℝ, ((∑ l, r l : ℝ) : EReal) = ∑ l, (r l : EReal) := fun r ↦
    map_sum (⟨⟨((↑) : ℝ → EReal), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) r Finset.univ
  by_cases hc0 : (Fintype.card ι : ℝ) = 0
  · have ha := h' 0
    rw [hc, hc0, _root_.inv_zero, zero_mul] at ha
    rw [hc, hc0, _root_.inv_zero, EReal.coe_zero, zero_mul]
    exact_mod_cast ha
  have hcpos : 0 < c := inv_pos.2 (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc0))
  -- every `∫ f_{X, l}⁻` is bounded independently of `X`
  have hbound : ∀ X l, (BX X l).toReal ≤ ∑ k, (P k).toReal - a / c := by
    intro X l
    have h1 := h' X
    rw [Finset.sum_sub_distrib] at h1
    have h2 : (BX X l).toReal ≤ ∑ k, (BX X k).toReal :=
      Finset.single_le_sum (fun k _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ l)
    have h3 : a / c ≤ ∑ k, (P k).toReal - ∑ k, (BX X k).toReal := (div_le_iff₀' hcpos).2 h1
    linarith
  have hBXtop : ∀ X l, BX X l ≠ ⊤ := fun X l ↦ ((integral_truncLog_normalizedTheta (hτ l)).2.2 X).ne
  have hBtop : ∀ l, B l ≠ ⊤ := by
    intro l
    have hle : B l ≤ ENNReal.ofReal (∑ k, (P k).toReal - a / c) :=
      le_of_tendsto' (hlim l) fun X ↦ by
        rw [← ENNReal.ofReal_toReal (hBXtop X l)]
        exact ENNReal.ofReal_le_ofReal (hbound X l)
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hreal : a ≤ c * ∑ l, ((P l).toReal - (B l).toReal) := by
    have hlimX : Tendsto (fun X : ℕ ↦ c * ∑ l, ((P l).toReal - (BX X l).toReal)) atTop
        (𝓝 (c * ∑ l, ((P l).toReal - (B l).toReal))) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun l _ ↦ tendsto_const_nhds.sub
        ((ENNReal.tendsto_toReal (hBtop l)).comp (hlim l)))
    exact ge_of_tendsto' hlimX h'
  have hterm : ∀ l, ((P l : ℝ≥0∞) : EReal) - ((B l : ℝ≥0∞) : EReal) =
      (((P l).toReal - (B l).toReal : ℝ) : EReal) := by
    intro l
    rw [EReal.coe_sub, EReal.coe_ennreal_toReal (hPtop l), EReal.coe_ennreal_toReal (hBtop l)]
  change (a : EReal) ≤ (c : EReal) * ∑ l, (((P l : ℝ≥0∞) : EReal) - ((B l : ℝ≥0∞) : EReal))
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← hsum, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  exact hreal

end Siegel
