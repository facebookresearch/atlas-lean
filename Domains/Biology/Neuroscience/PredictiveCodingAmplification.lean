/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier modes in a predictive-coding hierarchy

The identity-weight network has an implicit feedforward term: the layer below contributes
at the **new** time as well as at the old time. When `0 ≤ b < 1`, substituting a plane wave
on the two-sided lattice uniquely determines its time multiplier. For nonnegative prediction
weights `a`, `l` and `0 ≤ b < 1`, all modes have modulus at most one exactly when `a + l ≤ 1`.
This is a modal criterion, not an operator bound for arbitrary initial data.

Source: G. Faye, G. Fouilhé and R. VanRullen, *Mathematical Derivation of Wave Propagation
Properties in Hierarchical Neural Networks with Predictive Coding Feedback Dynamics* (2023),
equations (11)–(12) and “Study of the Amplification Factor Function”,
<https://doi.org/10.1007/s11538-023-01186-9>.
-/

namespace Domains.Biology.Neuroscience.PredictiveCodingAmplification

open Complex Filter Real

/-- The identity-weight update at every natural time and integer layer (Faye et al., (11)).
The instantaneous term uses the lower layer at the new time. The scalar ring permits both
the real model and its complexification, without assuming stability of either. -/
@[expose] public def IsSolution {K : Type*} [Ring K] (a b l : K) (u : ℕ → ℤ → K) : Prop :=
  ∀ n j, u (n + 1) j = b * u (n + 1) (j - 1) + a * u n (j - 1) +
    (1 - b - l - a) * u n j + l * u n (j + 1)

/-- A plane wave with time multiplier `r` and real spatial frequency `θ`, on integer layers. -/
@[expose] public noncomputable def planeWave (r : ℂ) (θ : ℝ) (n : ℕ) (j : ℤ) : ℂ :=
  r ^ n * Complex.exp ((j : ℂ) * θ * I)

/-- Fourier multiplier of the identity-weight update (Faye et al., (12)). The formula is
interpreted for `0 ≤ b < 1`, when its complex denominator never vanishes. -/
@[expose] public noncomputable def amplification (a b l θ : ℝ) : ℂ :=
  (a * Complex.exp (↑(-θ) * I) + (1 - (b : ℂ) - l - a) + l * Complex.exp (θ * I)) /
    (1 - b * Complex.exp (↑(-θ) * I))

private lemma denom_ne {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (θ : ℝ) :
    (1 - b * Complex.exp (↑(-θ) * I) : ℂ) ≠ 0 := by
  intro h
  have e := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hb] at e
  linarith

private lemma phase_add (j k : ℤ) (θ : ℝ) :
    Complex.exp (((j + k : ℤ) : ℂ) * θ * I) =
      Complex.exp ((j : ℂ) * θ * I) * Complex.exp ((k : ℂ) * θ * I) := by
  rw [Int.cast_add, add_mul, add_mul, Complex.exp_add]

/-- For `0 ≤ b < 1`, a plane wave on the entire integer lattice satisfies every update
exactly when its time multiplier is (12). This includes a vanishing multiplier. -/
public theorem planeWave_isSolution_iff (a b l θ : ℝ) (hb : 0 ≤ b) (hb' : b < 1) (r : ℂ) :
    IsSolution (a : ℂ) b l (planeWave r θ) ↔ r = amplification a b l θ := by
  rw [amplification, eq_div_iff (denom_ne hb hb' θ)]
  constructor
  · intro h
    have h₀ := h 0 0
    simp [planeWave] at h₀
    simp only [ofReal_neg, neg_mul]
    linear_combination h₀
  · intro h n j
    simp only [planeWave, sub_eq_add_neg j 1, phase_add, pow_succ]
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul, one_mul, ofReal_neg] at *
    linear_combination (r ^ n * Complex.exp ((j : ℂ) * θ * I)) * h

/-- The real component of a complex solution with real weights is a real layer trajectory. -/
public theorem IsSolution.re {a b l : ℝ} {u : ℕ → ℤ → ℂ}
    (h : IsSolution (a : ℂ) b l u) : IsSolution a b l (fun n j ↦ (u n j).re) := by
  intro n j
  simpa [Complex.mul_re] using congrArg Complex.re (h n j)

/-- The imaginary component of a complex solution with real weights is a real layer trajectory. -/
public theorem IsSolution.im {a b l : ℝ} {u : ℕ → ℤ → ℂ}
    (h : IsSolution (a : ℂ) b l u) : IsSolution a b l (fun n j ↦ (u n j).im) := by
  intro n j
  simpa [Complex.mul_im] using congrArg Complex.im (h n j)

/-- Difference of squared denominator and numerator norms in (12). The factorization applies
for all real weights and frequencies, independently of the nonvanishing of the denominator. -/
public theorem norm_gap (a b l θ : ℝ) :
    ‖(1 - b * Complex.exp (↑(-θ) * I) : ℂ)‖ ^ 2 -
      ‖a * Complex.exp (↑(-θ) * I) + (1 - (b : ℂ) - l - a) + l * Complex.exp (θ * I)‖ ^ 2 =
      2 * (1 - Real.cos θ) * ((b + (a + l)) * (1 - (a + l)) + 2 * a * l * (1 + Real.cos θ)) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  linear_combination (b ^ 2 - (l - a) ^ 2) * Real.sin_sq_add_cos_sq θ

private lemma gap_iff (a b l θ : ℝ) (hb : 0 ≤ b) (hb' : b < 1) :
    (‖amplification a b l θ‖ ≤ 1 ↔ 0 ≤ 2 * (1 - Real.cos θ) *
      ((b + (a + l)) * (1 - (a + l)) + 2 * a * l * (1 + Real.cos θ))) ∧
    (‖amplification a b l θ‖ = 1 ↔ 2 * (1 - Real.cos θ) *
      ((b + (a + l)) * (1 - (a + l)) + 2 * a * l * (1 + Real.cos θ)) = 0) := by
  rw [← norm_gap, amplification, norm_div]
  have hd := norm_pos_iff.mpr (denom_ne hb hb' θ)
  rw [div_le_one hd, div_eq_one_iff_eq hd.ne']
  constructor
  · rw [sub_nonneg, sq_le_sq₀ (norm_nonneg _) hd.le]
  · rw [sub_eq_zero, sq_eq_sq₀ hd.le (norm_nonneg _), eq_comm]

/-- With `0 ≤ b < 1`, the constant spatial mode has multiplier one for any real `a` and `l`. -/
public theorem amplification_zero (a b l : ℝ) (hb : 0 ≤ b) (hb' : b < 1) :
    amplification a b l 0 = 1 := by
  have hd := denom_ne hb hb' 0
  rw [amplification, div_eq_iff hd]
  simp

/-- With nonnegative prediction weights and `0 ≤ b < 1`, every frequency in the principal
interval is nonamplifying if and only if the two prediction weights sum to at most one. -/
public theorem all_modes_le_one_iff {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b < 1)
    (hl : 0 ≤ l) : (∀ θ ∈ Set.Icc (-π) π, ‖amplification a b l θ‖ ≤ 1) ↔ a + l ≤ 1 := by
  constructor
  · intro h
    have hπ := (gap_iff a b l π hb hb').1.mp (h π ⟨by linarith [pi_pos], le_rfl⟩)
    rw [Real.cos_pi] at hπ
    by_contra! hs
    have hneg := mul_neg_of_pos_of_neg (show 0 < b + (a + l) by linarith)
      (show 1 - (a + l) < 0 by linarith)
    linarith
  · intro hs θ _
    apply (gap_iff a b l θ hb hb').1.mpr
    have ht := Real.cos_le_one θ
    have ht' := Real.neg_one_le_cos θ
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hl) (by linarith)))

private lemma cos_eq_neg_one_iff {θ : ℝ} (hθ : θ ∈ Set.Icc (-π) π) :
    Real.cos θ = -1 ↔ θ = -π ∨ θ = π := by
  constructor
  · intro h
    have ht : |θ| ≤ π := abs_le.mpr hθ
    have he : |θ| = π := by
      apply ht.eq_of_not_lt
      intro hlt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) le_rfl hlt
      simp [Real.cos_abs, h] at this
    rcases le_total 0 θ with hn | hn
    · exact Or.inr ((abs_of_nonneg hn).symm.trans he)
    · rw [abs_of_nonpos hn] at he
      exact Or.inl (by linarith)
  · rintro (rfl | rfl) <;> simp

/-- On `[-π,π]`, for `a,l ≥ 0`, `0 ≤ b < 1`, `a+l ≤ 1`, this lists *all* unit-modulus
modes. All frequencies pass at zero weights and at either pure prediction endpoint;
otherwise only zero passes below threshold, with the Nyquist endpoints added at threshold. -/
public theorem norm_eq_one_iff {a b l θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b < 1)
    (hl : 0 ≤ l) (hs : a + l ≤ 1) (hθ : θ ∈ Set.Icc (-π) π) :
    ‖amplification a b l θ‖ = 1 ↔ θ = 0 ∨ (a = 0 ∧ b = 0 ∧ l = 0) ∨
      (a + l = 1 ∧ (θ = -π ∨ θ = π ∨ a = 0 ∨ l = 0)) := by
  rw [(gap_iff a b l θ hb hb').2]
  have hc := Real.cos_eq_one_iff_of_lt_of_lt (x := θ) (by linarith [pi_pos, hθ.1])
    (by linarith [pi_pos, hθ.2])
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (hc.mp (by rcases mul_eq_zero.mp h with hh | hh <;> linarith))
    have x := mul_nonneg (show 0 ≤ b + (a + l) by linarith) (sub_nonneg.mpr hs)
    have y := mul_nonneg (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ha) hl)
      (show 0 ≤ 1 + Real.cos θ by linarith [Real.neg_one_le_cos θ])
    rcases mul_eq_zero.mp (le_antisymm (by linarith) x) with h₁ | h₁
    · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
      rcases mul_eq_zero.mp (le_antisymm (by linarith) y) with h₂ | h₂
      · rcases mul_eq_zero.mp h₂ with h₃ | hl₀
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr hl₀))
      · rcases (cos_eq_neg_one_iff hθ).mp (by linarith) with he | he
        · exact Or.inl he
        · exact Or.inr (Or.inl he)
  · rintro (rfl | ⟨rfl, rfl, rfl⟩ | ⟨he, h | h | h | h⟩) <;> simp_all

/-- For all real `a`, `b`, and `l`, the multiplier at either `θ = -π` or `θ = π` is the real
quotient `(1 - b - 2 * (a + l)) / (1 + b)`. At `b = -1` its value is zero by totalized division. -/
public theorem amplification_endpoints (a b l : ℝ) :
    ∀ θ ∈ ({-π, π} : Set ℝ), amplification a b l θ =
      (((1 - b - 2 * (a + l)) / (1 + b) : ℝ) : ℂ) := by
  intro θ hθ
  rcases hθ with h | h
  all_goals
    change θ = _ at h
    subst θ
    simp [amplification, Complex.exp_ofReal_mul_I, -Complex.ofReal_neg]
    norm_num
    ring

/-- At the threshold `a+l=1`, for nonnegative `b` both Nyquist endpoints give multiplier `-1`.
They represent the same alternating spatial pattern, not two independent modes. -/
public theorem amplification_endpoints_of_sum_one {a b l θ : ℝ} (hb : 0 ≤ b) (hs : a + l = 1)
    (hθ : θ ∈ ({-π, π} : Set ℝ)) : amplification a b l θ = -1 := by
  rw [amplification_endpoints a b l θ hθ, hs]
  have he : (1 - b - 2 * 1) / (1 + b) = -1 :=
    (div_eq_iff (by linarith : 1 + b ≠ 0)).mpr (by ring)
  rw [he]
  norm_num

/-- Above `a+l=1`, with nonnegative instantaneous weight, there is a growing real solution:
its time-zero absolute value is one at every integer depth, its sign alternates in space,
and at each fixed depth its amplitude grows geometrically to infinity. -/
public theorem exists_growing_alternating {a b l : ℝ} (hb : 0 ≤ b) (hs : 1 < a + l) :
    ∃ (q : ℝ) (u : ℕ → ℤ → ℝ), q < -1 ∧ IsSolution a b l u ∧
      (∀ n j, u n j = q ^ n * (-1) ^ j) ∧ (∀ j, |u 0 j| = 1) ∧
      (∀ j, Tendsto (fun n ↦ |u n j|) atTop atTop) := by
  let q := (1 - b - 2 * (a + l)) / (1 + b)
  have hd : 0 < 1 + b := by linarith
  have hq : q < -1 := (div_lt_iff₀ hd).mpr (by linarith)
  have he : q * (1 + b) = 1 - b - 2 * (a + l) := (div_mul_cancel₀ _ hd.ne')
  refine ⟨q, fun n j ↦ q ^ n * (-1) ^ j, hq, ?_, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro n j
    simp only [pow_succ, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, div_neg, div_one]
    linear_combination q ^ n * (-1 : ℝ) ^ j * he
  · intro j
    simp [abs_zpow]
  · intro j
    simpa [abs_mul, abs_pow, abs_zpow] using
      tendsto_pow_atTop_atTop_of_one_lt (r := |q|) (by rw [abs_of_neg (by linarith)]; linarith)

/-- For nonnegative prediction weights and `0 ≤ b < 1`, every principal frequency has modulus
one exactly in the identity case or at one of the two pure prediction endpoints. -/
public theorem all_modes_eq_one_iff {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b < 1)
    (hl : 0 ≤ l) : (∀ θ ∈ Set.Icc (-π) π, ‖amplification a b l θ‖ = 1) ↔
      (a = 0 ∧ b = 0 ∧ l = 0) ∨ (a = 0 ∧ l = 1) ∨ (a = 1 ∧ l = 0) := by
  constructor
  · intro h
    have hs := (all_modes_le_one_iff ha hb hb' hl).mp fun θ hθ ↦ (h θ hθ).le
    have hi : π / 2 ∈ Set.Icc (-π) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    rcases (norm_eq_one_iff ha hb hb' hl hs hi).mp (h _ hi) with he | he | ⟨he, he'⟩
    · linarith [pi_pos]
    · exact Or.inl he
    · rcases he' with h₁ | h₁ | h₁ | h₁
      · linarith [pi_pos]
      · linarith [pi_pos]
      · exact Or.inr (Or.inl ⟨h₁, by linarith⟩)
      · exact Or.inr (Or.inr ⟨by linarith, h₁⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) θ hθ <;>
      apply (norm_eq_one_iff ha hb hb' hl (by norm_num) hθ).mpr <;> simp

end Domains.Biology.Neuroscience.PredictiveCodingAmplification
