/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.NormalizedTheta
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The integral of the logarithm of the normalized theta function is at most `0`

Let `τ` be in the Siegel upper half space `𝔖_g` and let `F_τ` be its normalized theta function
(`Siegel.normalizedTheta`). The function `(p, q) ↦ log |F_τ(τ p + q)|` on the torus
`(ℝ^g / ℤ^g)²`, with values in `[-∞, +∞)` (`log 0 = -∞`), is bounded above, so its integral against
the Lebesgue measure `dp dq` of the torus, a probability measure, is defined in `[-∞, +∞)`; and
this integral is at most `0` (`Siegel.integral_log_enorm_normalizedTheta_nonpos`). Gaudron and
Rémond use it for `τ` in Siegel's fundamental domain `𝔉_g ⊆ 𝔖_g`; the proof only uses `τ ∈ 𝔖_g`.

The logarithm here is `ENNReal.log ‖F_τ(τ p + q)‖ₑ`, with values in `EReal` and `log 0 = ⊥`.
The torus is represented by the cube `[0, 1)^g × [0, 1)^g`. The integral of a function `ℓ` with
values in `[-∞, +∞)` is `∫ ℓ⁺ - ∫ ℓ⁻`, with `ℓ⁺ = max(ℓ, 0)` and `ℓ⁻ = max(-ℓ, 0)` written
`ℓ.toENNReal` and `(-ℓ).toENNReal`; it is defined in `[-∞, +∞)` when `∫ ℓ⁺ < ∞`, and it is at
most `0` exactly when `∫ ℓ⁺ ≤ ∫ ℓ⁻`. These two statements about lower Lebesgue integrals are the
statement proved.

## Proof

For `t ≥ 0`, `log t ≤ (t² - 1) / 2` (with `log 0 = -∞`; for `t > 0` this is `log s ≤ s - 1` at
`s = t²`). So pointwise `ℓ⁺ ≤ h⁺` and `h⁻ ≤ ℓ⁻` for `ℓ = log |F_τ|` and `h = (|F_τ|² - 1) / 2`.
The function `h` is integrable, with `∫ h = (∫ |F_τ|² - 1) / 2 = 0`
(`Siegel.integral_norm_sq_normalizedTheta`), so `∫ h⁺ = ∫ h⁻ < ∞`, and
`∫ ℓ⁺ ≤ ∫ h⁺ = ∫ h⁻ ≤ ∫ ℓ⁻`. Gaudron and Rémond write this step through the concavity of the
logarithm, `½ ∫ log |F_τ|² ≤ ½ log ∫ |F_τ|² = 0`; the inequality `log s ≤ s - 1` gives the same
bound and also covers the zeros of `F_τ`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Corollaire 8.4, p. 400 ("par concavité du
logarithme", with Lemme 8.2 (1)).
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory
open scoped Real

namespace Siegel

variable {g : ℕ}

/-- **$\log |F_\tau|$ is bounded above**: for $\tau \in \mathfrak S_g$ there is a real $C$ with
$\log |F_\tau(\tau p + q)| \le C$ for all $p, q \in \mathbb R^g$, the logarithm taking the value
$-\infty$ at the zeros of $F_\tau$. -/
public theorem exists_log_enorm_normalizedTheta_mulVec_add_le {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) :
    ∃ C : ℝ, ∀ p q : Fin g → ℝ,
      ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q)‖ₑ ≤ C := by
  set K : Set ((Fin g → ℝ) × (Fin g → ℝ)) :=
    (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (continuous_normalizedTheta_mulVec_add hτ).continuousOn
  have hbound : ∀ p q : Fin g → ℝ, ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q)‖ ≤ M := by
    intro p q
    set p₀ : Fin g → ℝ := fun i ↦ Int.fract (p i)
    set q₀ : Fin g → ℝ := fun i ↦ Int.fract (q i)
    have hz : τ *ᵥ (ofReal ∘ p) + ofReal ∘ q = (τ *ᵥ (ofReal ∘ p₀) + ofReal ∘ q₀) +
        (τ *ᵥ (fun i ↦ ((⌊p i⌋ : ℤ) : ℂ)) + fun i ↦ ((⌊q i⌋ : ℤ) : ℂ)) := by
      have hp : (ofReal ∘ p) = ofReal ∘ p₀ + fun i ↦ ((⌊p i⌋ : ℤ) : ℂ) := by
        ext i
        simp only [Function.comp_apply, Pi.add_apply, p₀]
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]
      have hq : (ofReal ∘ q) = ofReal ∘ q₀ + fun i ↦ ((⌊q i⌋ : ℤ) : ℂ) := by
        ext i
        simp only [Function.comp_apply, Pi.add_apply, q₀]
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]
      rw [hp, hq, mulVec_add]
      abel
    rw [hz, norm_normalizedTheta_add_lattice hτ]
    have hmem : (p₀, q₀) ∈ K := by
      refine ⟨fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
    simpa using hM _ hmem
  refine ⟨M, fun p q ↦ ?_⟩
  rcases (norm_nonneg (normalizedTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q))).eq_or_lt with h0 | hpos
  · rw [← ofReal_norm, ← h0, ENNReal.ofReal_zero, ENNReal.log_zero]
    exact bot_le
  · rw [← ofReal_norm, ENNReal.log_ofReal_of_pos hpos, EReal.coe_le_coe_iff]
    exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith [hbound p q])

/- For `t ≥ 0`: `max(log t, 0) ≤ max((t² - 1) / 2, 0)`, with `log 0 = -∞`. -/
private lemma toENNReal_log_ofReal_le (t : ℝ) (ht : 0 ≤ t) :
    (ENNReal.log (ENNReal.ofReal t)).toENNReal ≤ ENNReal.ofReal ((t ^ 2 - 1) / 2) := by
  rcases ht.eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.toENNReal_bot]
    exact bot_le
  · rw [ENNReal.log_ofReal_of_pos hpos, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
      EReal.toReal_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Real.log_le_sub_one_of_pos (pow_pos hpos 2)
    rw [Real.log_pow] at h
    push_cast at h
    linarith

/- For `t ≥ 0`: `max(-(t² - 1) / 2, 0) ≤ max(-log t, 0)`, with `-log 0 = +∞`. -/
private lemma ofReal_le_toENNReal_neg_log_ofReal (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (-((t ^ 2 - 1) / 2)) ≤ (-ENNReal.log (ENNReal.ofReal t)).toENNReal := by
  rcases ht.eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.neg_bot, EReal.toENNReal_top]
    exact le_top
  · rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_neg,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Real.log_le_sub_one_of_pos (pow_pos hpos 2)
    rw [Real.log_pow] at h
    push_cast at h
    linarith

/-- **The integral of the logarithm of the normalized theta function is at most $0$.** Let
$\tau \in \mathfrak S_g$ and $\ell(p, q) = \log |F_\tau(\tau p + q)|$, with values in
$[-\infty, +\infty)$ (`ENNReal.log`, $\log 0 = -\infty$). Then $\ell$ is bounded above on
$\mathbb R^g \times \mathbb R^g$; its positive part has finite integral over the cube
$[0, 1)^g \times [0, 1)^g$, which represents the torus $(\mathbb R^g / \mathbb Z^g)^2$ with its
Lebesgue probability measure, so that $\int \ell = \int \ell^+ - \int \ell^-$ is defined in
$[-\infty, +\infty)$; and $\int \ell^+ \le \int \ell^-$, that is $\int \ell \le 0$.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Corollaire 8.4, p. 400, with Lemme 8.2 (1),
p. 396. -/
public theorem integral_log_enorm_normalizedTheta_nonpos {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) :
    (∃ C : ℝ, ∀ p q : Fin g → ℝ,
      ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q)‖ₑ ≤ C) ∧
    ∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        (ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal < ⊤ ∧
    ∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        (ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal ≤
      ∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        (-ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal := by
  set S : Set ((Fin g → ℝ) × (Fin g → ℝ)) :=
    (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) with hS
  set t : (Fin g → ℝ) × (Fin g → ℝ) → ℝ :=
    fun pq ↦ ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ with ht
  set h : (Fin g → ℝ) × (Fin g → ℝ) → ℝ := fun pq ↦ (t pq ^ 2 - 1) / 2 with hh
  have hvol : volume S = 1 := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico]
    simp
  have hsq : ∫ pq in S, t pq ^ 2 = 1 := integral_norm_sq_normalizedTheta hτ
  have hsqint : IntegrableOn (fun pq ↦ t pq ^ 2) S :=
    Integrable.of_integral_ne_zero (by rw [hsq]; exact one_ne_zero)
  have hfin : IsFiniteMeasure (volume.restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, hvol]
    exact ENNReal.one_lt_top
  have hhint : IntegrableOn h S := (hsqint.sub (integrable_const 1)).div_const 2
  have hhzero : ∫ pq in S, h pq = 0 := by
    rw [hh, integral_div, integral_sub hsqint (integrable_const 1), hsq, setIntegral_const,
      measureReal_def, hvol]
    simp
  have hpos_lt : ∫⁻ pq in S, ENNReal.ofReal (h pq) < ⊤ := hhint.lintegral_lt_top
  have hneg_lt : ∫⁻ pq in S, ENNReal.ofReal (-h pq) < ⊤ := hhint.neg.lintegral_lt_top
  have heq : ∫⁻ pq in S, ENNReal.ofReal (h pq) = ∫⁻ pq in S, ENNReal.ofReal (-h pq) := by
    have h0 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hhint
    rw [hhzero, eq_comm, sub_eq_zero] at h0
    exact (ENNReal.toReal_eq_toReal_iff' hpos_lt.ne hneg_lt.ne).1 h0
  have hle₁ : ∫⁻ pq in S,
      (ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal ≤
        ∫⁻ pq in S, ENNReal.ofReal (h pq) := by
    refine lintegral_mono fun pq ↦ ?_
    rw [← ofReal_norm]
    exact toENNReal_log_ofReal_le _ (norm_nonneg _)
  have hle₂ : ∫⁻ pq in S, ENNReal.ofReal (-h pq) ≤ ∫⁻ pq in S,
      (-ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal := by
    refine lintegral_mono fun pq ↦ ?_
    rw [← ofReal_norm]
    exact ofReal_le_toENNReal_neg_log_ofReal _ (norm_nonneg _)
  exact ⟨exists_log_enorm_normalizedTheta_mulVec_add_le hτ, hle₁.trans_lt hpos_lt,
    hle₁.trans (heq ▸ hle₂)⟩

end Siegel
