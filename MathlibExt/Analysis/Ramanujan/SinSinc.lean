/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Sine, cosine and sinc on `(0, π / 2)`

Elementary facts about `sin`, `cos`, `arcsin` and `sinc` on `(0, π / 2)` shared by the
Chapter 9 entries of Ramanujan's notebooks, and the auxiliary functions
`θ ↦ cos θ / sinc θ` and `θ ↦ θ * log (sin θ)` that their integrals over `[0, π / 2]` use.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.SinSinc

noncomputable section

/-- For `θ ∈ (0, π / 2)`, both `sin θ` and `cos θ` lie in `(0, 1)`. -/
lemma sin_cos_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.sin θ ∈ Set.Ioo 0 1 ∧ Real.cos θ ∈ Set.Ioo 0 1 := by
  have hpi := Real.pi_pos
  rw [Set.mem_Ioo] at hθ
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_ne : Real.sin θ ≠ 1 := by
    intro h
    have hsq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    rw [h] at hsq
    nlinarith [hsq, hcos_pos, sq_nonneg (Real.cos θ)]
  have hcos_ne : Real.cos θ ≠ 1 := by
    intro h
    have hsq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    rw [h] at hsq
    nlinarith [hsq, hsin_pos, sq_nonneg (Real.sin θ)]
  refine ⟨⟨hsin_pos, lt_of_le_of_ne (Real.sin_le_one θ) hsin_ne⟩,
    ⟨hcos_pos, lt_of_le_of_ne (Real.cos_le_one θ) hcos_ne⟩⟩

/-- For `θ ∈ (0, π / 2)`, the norms of `sin θ` and `cos θ` are less than `1` and both are
nonzero. -/
lemma norm_lt_one_and_ne_zero_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ‖Real.sin θ‖ < 1 ∧ ‖Real.cos θ‖ < 1 ∧ Real.sin θ ≠ 0 ∧ Real.cos θ ≠ 0 := by
  have hmem := sin_cos_mem_Ioo hθ
  simp only [Set.mem_Ioo] at hmem
  have hsin_norm : ‖Real.sin θ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hmem.1.1, hmem.1.2]
  have hcos_norm : ‖Real.cos θ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hmem.2.1, hmem.2.2]
  exact ⟨hsin_norm, hcos_norm, ne_of_gt hmem.1.1, ne_of_gt hmem.2.1⟩

/-- For `x ∈ (0, π / 4)`, both `x` and `2 * x` lie in `(0, π / 2)`. -/
lemma mem_pi_div_two_of_pi_div_four {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    x ∈ Set.Ioo 0 (Real.pi / 2) ∧ 2 * x ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hpi := Real.pi_pos
  rw [Set.mem_Ioo] at hx ⊢
  constructor
  · constructor <;> linarith [hx.1, hx.2]
  · constructor <;> linarith [hx.1, hx.2]

/-- For `x ∈ (0, π / 4)`, `arcsin (cos x) = π / 2 - x`. -/
lemma arcsin_cos_of_mem {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    Real.arcsin (Real.cos x) = Real.pi / 2 - x := by
  have hpi := Real.pi_pos
  rw [Set.mem_Ioo] at hx
  have hmem : Real.pi / 2 - x ∈ Set.Ioo 0 (Real.pi / 2) := by
    rw [Set.mem_Ioo]
    constructor <;> linarith [hx.1, hx.2]
  have hsin : Real.sin (Real.pi / 2 - x) = Real.cos x := Real.sin_pi_div_two_sub x
  have harcsin := Real.arcsin_sin (by linarith [hmem.1, Real.pi_pos]) hmem.2.le
  rw [hsin] at harcsin
  exact harcsin

/-- `sin θ = θ * sinc θ` for every real `θ`. -/
lemma sin_eq_mul_sinc (θ : ℝ) :
    Real.sin θ = θ * Real.sinc θ := by
  by_cases h0 : θ = 0
  · subst h0
    simp only [Real.sin_zero, Real.sinc_zero, zero_mul]
  · rw [Real.sinc_of_ne_zero h0]
    field_simp

/-- The function `θ ↦ cos θ / sinc θ`, which equals `θ cos θ / sin θ` for
`θ ∈ (0, π / 2)` (`cosDivSinc_eq_mul_div`) and is continuous on `[0, π / 2]`. -/
def cosDivSinc (θ : ℝ) : ℝ := Real.cos θ / Real.sinc θ

/-- `cosDivSinc` is continuous on `[0, π / 2]`. -/
lemma continuousOn_cosDivSinc :
    ContinuousOn cosDivSinc (Set.Icc 0 (Real.pi / 2)) := by
  unfold cosDivSinc
  exact Real.continuous_cos.continuousOn.div Real.continuous_sinc.continuousOn
    (fun θ hθ => ne_of_gt (Real.sinc_pos (by
      rw [abs_of_nonneg hθ.1]; linarith [hθ.2, Real.pi_pos])))

/-- For `θ ∈ (0, π / 2)`, `cosDivSinc θ = θ * cos θ / sin θ`. -/
lemma cosDivSinc_eq_mul_div {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    cosDivSinc θ = θ * Real.cos θ / Real.sin θ := by
  unfold cosDivSinc
  have hne : θ ≠ 0 := ne_of_gt (Set.mem_Ioo.mp hθ).1
  rw [Real.sinc_of_ne_zero hne]
  have hsin_ne : Real.sin θ ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (Set.mem_Ioo.mp hθ).1 (by
      have hpi := Real.pi_pos
      have h2 := (Set.mem_Ioo.mp hθ).2
      linarith))
  field_simp

/-- The function `θ ↦ θ * log (sin θ)`. -/
def mulLogSin (θ : ℝ) : ℝ := θ * Real.log (Real.sin θ)

/-- For `θ ∈ (0, π / 2)`, the derivative of `mulLogSin` at `θ` is
`log (sin θ) + cosDivSinc θ`. -/
lemma hasDerivAt_mulLogSin {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt mulLogSin (Real.log (Real.sin θ) + cosDivSinc θ) θ := by
  have hsin_ne : Real.sin θ ≠ 0 :=
    (norm_lt_one_and_ne_zero_of_mem_Ioo hθ).2.2.1
  have hlogsin : HasDerivAt (fun θ : ℝ => Real.log (Real.sin θ))
      ((Real.sin θ)⁻¹ * Real.cos θ) θ :=
    (Real.hasDerivAt_log hsin_ne).comp θ (Real.hasDerivAt_sin θ)
  have hid : HasDerivAt (fun θ : ℝ => θ) 1 θ := hasDerivAt_id' θ
  have hprod : HasDerivAt (fun θ : ℝ => θ * Real.log (Real.sin θ))
      (1 * Real.log (Real.sin θ) + θ * ((Real.sin θ)⁻¹ * Real.cos θ)) θ :=
    hid.mul hlogsin
  have hDeq : 1 * Real.log (Real.sin θ) + θ * ((Real.sin θ)⁻¹ * Real.cos θ)
      = Real.log (Real.sin θ) + cosDivSinc θ := by
    rw [cosDivSinc_eq_mul_div hθ]
    ring
  rw [hDeq] at hprod
  exact hprod

/-- `mulLogSin` is continuous on `[0, π / 2]`. -/
lemma continuousOn_mulLogSin :
    ContinuousOn mulLogSin (Set.Icc 0 (Real.pi / 2)) := by
  have hB : ContinuousOn (fun θ : ℝ => θ * Real.log θ)
      (Set.Icc 0 (Real.pi / 2)) :=
    Real.continuous_mul_log.continuousOn
  have hsinc_on : ContinuousOn Real.sinc (Set.Icc 0 (Real.pi / 2)) :=
    Real.continuous_sinc.continuousOn
  have hlog_sinc_on : ContinuousOn (fun θ : ℝ => Real.log (Real.sinc θ))
      (Set.Icc 0 (Real.pi / 2)) :=
    Real.continuousOn_log.comp hsinc_on (fun θ hθ => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_of_gt (Real.sinc_pos (by rw [abs_of_nonneg hθ.1]; linarith [hθ.2, Real.pi_pos])))
  have hC : ContinuousOn (fun θ : ℝ => θ * Real.log (Real.sinc θ))
      (Set.Icc 0 (Real.pi / 2)) :=
    continuousOn_id.mul hlog_sinc_on
  have hBC : ContinuousOn
      (fun θ : ℝ => θ * Real.log θ + θ * Real.log (Real.sinc θ))
      (Set.Icc 0 (Real.pi / 2)) :=
    hB.add hC
  have hEq : Set.EqOn mulLogSin
      (fun θ : ℝ => θ * Real.log θ + θ * Real.log (Real.sinc θ))
      (Set.Icc 0 (Real.pi / 2)) := by
    intro θ hθ
    unfold mulLogSin
    by_cases h0 : θ = 0
    · subst h0
      simp only [Real.sin_zero, Real.log_zero, Real.sinc_zero, Real.log_one,
        zero_mul, add_zero]
    · have hsinc_ne : Real.sinc θ ≠ 0 :=
        ne_of_gt (Real.sinc_pos (by rw [abs_of_nonneg hθ.1]; linarith [hθ.2, Real.pi_pos]))
      have hsin_eq := sin_eq_mul_sinc θ
      have hlog : Real.log (Real.sin θ)
          = Real.log θ + Real.log (Real.sinc θ) := by
        rw [hsin_eq, Real.log_mul h0 hsinc_ne]
      rw [hlog, mul_add]
  exact hBC.congr hEq

end

end MathlibExt.Analysis.Ramanujan.SinSinc
