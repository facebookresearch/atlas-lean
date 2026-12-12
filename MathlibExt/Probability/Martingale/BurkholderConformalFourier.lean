/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderConformalMultiplier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# The Beurling-scheme pairing on the Fourier side, and its scaling limit

`pathAvg_pair_beurScheme_final` writes the discrete pairing `E_z Re(Y_N · conj g(W_N))` at a
start `z` as `h² Σ_{m<N} E_z Re(κ · modeA(A^{N-m-1} f)(W_m) · conj modeC(A^{N-m-1} g)(W_m))`.
This module integrates the start over `ℂ` and moves the result to the Fourier side, then takes the
scaling limit `h → 0`, `N h² ≥ T`, `T → ∞`.

Fourier convention (Mathlib's): `𝓕 φ ξ = ∫ e^{-2πi⟨z, ξ⟩} φ z dz`, so a translate `φ(· + a)` has
transform `e^{2πi⟨a, ξ⟩} 𝓕 φ ξ` (`fourier_comp_add_right`).

* `fourier_latAvg`, `fourier_heatIt`, `fourier_modeA`, `fourier_modeC`: the four-point average and
  its modes are Fourier multipliers, with symbols `symA`, `symA ^ j`, `i·symD/(2h)` and
  `i·conj symD/(2h)`.
* `integral_mul_conj_eq_fourier` (Parseval for `u` continuous, integrable with integrable `𝓕 u`,
  `v` integrable): `∫ u · conj v = ∫ 𝓕u · conj 𝓕v`.
* **`integral_pathAvg_pair_beurScheme`**: integrating the start over `ℂ`,
  `∫ E_z Re(Y_N · conj g(W_N)) dz = Re ∫ κ · bjMult h N ξ · 𝓕f ξ · conj 𝓕g ξ dξ` exactly,
  for every `h ≠ 0` and `N`.
* **`integral_bjMult_close`** (dominated convergence, dominant `‖w‖`, pointwise `bjMult_close`):
  for integrable `w` and `ε > 0` there are `T₀` and `δ > 0` with
  `‖∫ bjMult h N ξ · w ξ - ∫ (conj ξ/(2ξ)) · w ξ‖ ≤ ε` whenever `0 < |h| ≤ δ` and `T₀ ≤ N h²`.
* **`integral_pathAvg_pair_beurScheme_close`**: the two combined, the integrated discrete pairing is
  within `ε` of `Re ((κ/2) ∫ (conj ξ/ξ) · 𝓕f ξ · conj 𝓕g ξ)`, half of the Beurling pairing.
-/

open Complex ComplexConjugate Filter Topology MeasureTheory
open scoped FourierTransform

/-! ### Translates and four-point combinations on the Fourier side -/

/-- The character `e^{2πi⟨a, ξ⟩}` by which a translate by `a` multiplies the Fourier transform. -/
noncomputable def charE (a ξ : ℂ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * inner ℝ a ξ) * I)

lemma norm_charE (a ξ : ℂ) : ‖charE a ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- Fourier transform of a translate (same as the private `fourier_translate` of
`MathlibExt.Analysis.BeurlingAhlforsMartingaleBound`). -/
lemma fourier_comp_add_right (φ : ℂ → ℂ) (a ξ : ℂ) :
    𝓕 (fun z : ℂ => φ (z + a)) ξ = charE a ξ * 𝓕 φ ξ := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  have hmp : MeasurePreserving (fun z : ℂ => z + a) volume volume :=
    measurePreserving_add_right volume a
  have hcomp := hmp.integral_comp (measurableEmbedding_addRight a)
    (fun w : ℂ => charE a ξ * (Complex.exp (↑(-2 * Real.pi * inner ℝ w ξ) * Complex.I) • φ w))
  rw [← hcomp]
  congr 1
  funext z
  simp only [charE, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_add_left]
  push_cast
  ring

/-- A weighted four-point combination `Σ_ε φ(z + h ε) · w ε`. `latAvg`, `modeA`, `modeC` are of
this form. -/
noncomputable def fourComb (h : ℝ) (w : Fin 4 → ℂ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j, φ (z + h * stepDir j) * w j

lemma integrable_fourComb (h : ℝ) (w : Fin 4 → ℂ) {φ : ℂ → ℂ} (hφ : Integrable φ) :
    Integrable (fourComb h w φ) := by
  unfold fourComb
  exact integrable_finsetSum _ fun j _ => (hφ.comp_add_right _).mul_const _

lemma continuous_fourComb (h : ℝ) (w : Fin 4 → ℂ) {φ : ℂ → ℂ} (hφ : Continuous φ) :
    Continuous (fourComb h w φ) := by
  unfold fourComb
  fun_prop

lemma norm_fourComb_le (h : ℝ) (w : Fin 4 → ℂ) {φ : ℂ → ℂ} {M : ℝ} (hφ : ∀ z, ‖φ z‖ ≤ M)
    (z : ℂ) : ‖fourComb h w φ z‖ ≤ M * ∑ j, ‖w j‖ := by
  unfold fourComb
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hφ _) (norm_nonneg _)

/-- The symbol of a four-point combination. -/
noncomputable def fourSym (h : ℝ) (w : Fin 4 → ℂ) (ξ : ℂ) : ℂ :=
  ∑ j, charE (h * stepDir j) ξ * w j

lemma fourier_fourComb (h : ℝ) (w : Fin 4 → ℂ) {φ : ℂ → ℂ} (hφ : Integrable φ) (ξ : ℂ) :
    𝓕 (fourComb h w φ) ξ = fourSym h w ξ * 𝓕 φ ξ := by
  have hint : ∀ j : Fin 4, Integrable (fun z : ℂ =>
      Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * I) • (φ (z + h * stepDir j) * w j)) := by
    intro j
    have h1 : Integrable (fun z : ℂ => φ (z + h * stepDir j) * w j) :=
      (hφ.comp_add_right _).mul_const _
    simp only [smul_eq_mul]
    refine h1.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    exact Eventually.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le
  have hj : ∀ j : Fin 4, (∫ z : ℂ, Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * I) •
      (φ (z + h * stepDir j) * w j)) = charE (h * stepDir j) ξ * w j * 𝓕 φ ξ := by
    intro j
    have e := fourier_comp_add_right φ (h * stepDir j) ξ
    rw [Real.fourier_eq'] at e
    simp only [smul_eq_mul] at e ⊢
    calc (∫ z : ℂ, Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * I) * (φ (z + h * stepDir j) * w j))
        = (∫ z : ℂ, Complex.exp (↑(-2 * Real.pi * inner ℝ z ξ) * I) * φ (z + h * stepDir j))
            * w j := by
          rw [← integral_mul_const]; congr 1; funext z; ring
      _ = charE (h * stepDir j) ξ * w j * 𝓕 φ ξ := by rw [e]; ring
  rw [Real.fourier_eq']
  simp only [fourComb, Finset.smul_sum]
  rw [integral_finsetSum _ fun j _ => hint j]
  simp only [hj, fourSym, Finset.sum_mul]

/-! ### The symbols of `latAvg`, `modeA`, `modeC` -/

lemma charE_eq (a ξ : ℂ) :
    charE a ξ =
      Real.cos (2 * Real.pi * inner ℝ a ξ) + Real.sin (2 * Real.pi * inner ℝ a ξ) * I := by
  rw [charE, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma charE_stepDir (h : ℝ) (ξ : ℂ) :
    charE (h * stepDir 0) ξ = Real.cos (2 * Real.pi * h * ξ.re) +
        Real.sin (2 * Real.pi * h * ξ.re) * I ∧
    charE (h * stepDir 1) ξ = Real.cos (2 * Real.pi * h * ξ.im) +
        Real.sin (2 * Real.pi * h * ξ.im) * I ∧
    charE (h * stepDir 2) ξ = Real.cos (2 * Real.pi * h * ξ.re) -
        Real.sin (2 * Real.pi * h * ξ.re) * I ∧
    charE (h * stepDir 3) ξ = Real.cos (2 * Real.pi * h * ξ.im) -
        Real.sin (2 * Real.pi * h * ξ.im) * I := by
  have i0 : inner ℝ ((h : ℂ) * stepDir 0) ξ = h * ξ.re := by
    simp [Complex.inner, stepDir]; ring
  have i1 : inner ℝ ((h : ℂ) * stepDir 1) ξ = h * ξ.im := by
    simp [Complex.inner, stepDir]; ring
  have i2 : inner ℝ ((h : ℂ) * stepDir 2) ξ = -(h * ξ.re) := by
    simp [Complex.inner, stepDir]; ring
  have i3 : inner ℝ ((h : ℂ) * stepDir 3) ξ = -(h * ξ.im) := by
    simp [Complex.inner, stepDir]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [charE_eq]
  · rw [i0, ← mul_assoc]
  · rw [i1, ← mul_assoc]
  · rw [i2, mul_neg, Real.cos_neg, Real.sin_neg, ← mul_assoc]; push_cast; ring
  · rw [i3, mul_neg, Real.cos_neg, Real.sin_neg, ← mul_assoc]; push_cast; ring

lemma latAvg_eq_fourComb (h : ℝ) (φ : ℂ → ℂ) : latAvg h φ = fourComb h (fun _ => 1 / 4) φ := by
  funext z
  simp only [latAvg, fourComb, Finset.sum_div]
  congr 1; funext j; ring

lemma modeA_eq_fourComb (h : ℝ) (φ : ℂ → ℂ) :
    modeA h φ = fourComb h (fun j => conj (stepDir j) / (4 * h)) φ := by
  funext z
  simp only [modeA, fourComb, Finset.sum_div]
  congr 1; funext j; ring

lemma modeC_eq_fourComb (h : ℝ) (φ : ℂ → ℂ) :
    modeC h φ = fourComb h (fun j => stepDir j / (4 * h)) φ := by
  funext z
  simp only [modeC, fourComb, Finset.sum_div]
  congr 1; funext j; ring

lemma fourSym_latAvg (h : ℝ) (ξ : ℂ) : fourSym h (fun _ => 1 / 4) ξ = symA h ξ := by
  obtain ⟨e0, e1, e2, e3⟩ := charE_stepDir h ξ
  simp only [fourSym, Fin.sum_univ_four, e0, e1, e2, e3, symA]
  push_cast
  ring

lemma fourSym_modeA {h : ℝ} (hh : h ≠ 0) (ξ : ℂ) :
    fourSym h (fun j => conj (stepDir j) / (4 * h)) ξ = I * symD h ξ / (2 * h) := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  obtain ⟨e0, e1, e2, e3⟩ := charE_stepDir h ξ
  simp only [fourSym, Fin.sum_univ_four, e0, e1, e2, e3]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, stepDir, symD]
  field_simp
  ring_nf

lemma fourSym_modeC {h : ℝ} (hh : h ≠ 0) (ξ : ℂ) :
    fourSym h (fun j => stepDir j / (4 * h)) ξ = I * conj (symD h ξ) / (2 * h) := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  obtain ⟨e0, e1, e2, e3⟩ := charE_stepDir h ξ
  simp only [fourSym, Fin.sum_univ_four, e0, e1, e2, e3]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, stepDir, symD]
  field_simp
  ring_nf

/-! ### The heat iterates and the modes as Fourier multipliers -/

lemma integrable_heatIt (h : ℝ) {φ : ℂ → ℂ} (hφ : Integrable φ) :
    ∀ k, Integrable (heatIt h φ k)
  | 0 => hφ
  | k + 1 => by
    rw [heatIt, latAvg_eq_fourComb]; exact integrable_fourComb _ _ (integrable_heatIt h hφ k)

lemma continuous_heatIt (h : ℝ) {φ : ℂ → ℂ} (hφ : Continuous φ) :
    ∀ k, Continuous (heatIt h φ k)
  | 0 => hφ
  | k + 1 => by
    rw [heatIt, latAvg_eq_fourComb]; exact continuous_fourComb _ _ (continuous_heatIt h hφ k)

lemma fourier_heatIt (h : ℝ) {φ : ℂ → ℂ} (hφ : Integrable φ) :
    ∀ (k : ℕ) (ξ : ℂ), 𝓕 (heatIt h φ k) ξ = (symA h ξ : ℂ) ^ k * 𝓕 φ ξ
  | 0, ξ => by simp [heatIt]
  | k + 1, ξ => by
    rw [heatIt, latAvg_eq_fourComb, fourier_fourComb _ _ (integrable_heatIt h hφ k),
      fourSym_latAvg, fourier_heatIt h hφ k ξ]
    ring

lemma fourier_modeA_heatIt {h : ℝ} (hh : h ≠ 0) {φ : ℂ → ℂ} (hφ : Integrable φ) (k : ℕ)
    (ξ : ℂ) : 𝓕 (modeA h (heatIt h φ k)) ξ =
      I * symD h ξ / (2 * h) * (symA h ξ : ℂ) ^ k * 𝓕 φ ξ := by
  rw [modeA_eq_fourComb, fourier_fourComb _ _ (integrable_heatIt h hφ k), fourSym_modeA hh,
    fourier_heatIt h hφ k ξ]
  ring

lemma fourier_modeC_heatIt {h : ℝ} (hh : h ≠ 0) {φ : ℂ → ℂ} (hφ : Integrable φ) (k : ℕ)
    (ξ : ℂ) : 𝓕 (modeC h (heatIt h φ k)) ξ =
      I * conj (symD h ξ) / (2 * h) * (symA h ξ : ℂ) ^ k * 𝓕 φ ξ := by
  rw [modeC_eq_fourComb, fourier_fourComb _ _ (integrable_heatIt h hφ k), fourSym_modeC hh,
    fourier_heatIt h hφ k ξ]
  ring

/-! ### Parseval -/

/-- Fubini pairing identity for a bounded multiplier (copied from the private
`integral_fourierInv_mul_conj` of `MathlibExt.Analysis.BeurlingAhlforsMartingaleBound`). -/
lemma integral_fourierInv_mul_conj' {m f g : ℂ → ℂ} {C : ℝ}
    (hm_meas : Measurable m) (hm_bound : ∀ ξ, ‖m ξ‖ ≤ C)
    (hff_int : Integrable (𝓕 f)) (hg_int : Integrable g) :
    (∫ z : ℂ, (𝓕⁻ (fun ξ => m ξ * 𝓕 f ξ) z) * conj (g z)) =
      ∫ ξ : ℂ, m ξ * 𝓕 f ξ * conj (𝓕 g ξ) := by
  have hmff : Integrable (fun ξ => m ξ * 𝓕 f ξ) :=
    (hff_int.norm.const_mul (max C 0)).mono'
      (hm_meas.aestronglyMeasurable.mul hff_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hm_bound ξ).trans (le_max_left _ _)) (norm_nonneg _))
  let Φ : ℂ × ℂ → ℂ := fun p =>
    Complex.exp (↑(2 * Real.pi * inner ℝ p.1 p.2) * Complex.I) * (m p.2 * 𝓕 f p.2) * conj (g p.1)
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    have hdom : Integrable (fun p : ℂ × ℂ => ‖g p.1‖ * ‖m p.2 * 𝓕 f p.2‖) (volume.prod volume) :=
      hg_int.norm.mul_prod hmff.norm
    refine hdom.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable
          (fun p : ℂ × ℂ => Complex.exp (↑(2 * Real.pi * inner ℝ p.1 p.2) * Complex.I))
          (volume.prod volume) :=
        (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℂ × ℂ => m p.2 * 𝓕 f p.2) (volume.prod volume) :=
        hmff.aestronglyMeasurable.comp_snd
      have h3 : AEStronglyMeasurable (fun p : ℂ × ℂ => conj (g p.1)) (volume.prod volume) :=
        (Complex.continuous_conj.comp_aestronglyMeasurable hg_int.aestronglyMeasurable).comp_fst
      exact (h1.mul h2).mul h3
    · filter_upwards with p
      simp only [Φ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        RCLike.norm_conj]
      rw [mul_comm]
  have hlhs :
      (∫ z : ℂ, (𝓕⁻ (fun ξ => m ξ * 𝓕 f ξ) z) * conj (g z)) =
      ∫ z : ℂ, ∫ ξ : ℂ, Φ (z, ξ) := by
    congr 1
    funext z
    rw [Real.fourierInv_eq']
    simp only [smul_eq_mul, ← integral_mul_const]
    congr 1
    funext ξ
    simp only [Φ, real_inner_comm]
  rw [hlhs, integral_integral_swap hΦ_int]
  congr 1
  funext ξ
  have hconj_int :
      (∫ z : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) * conj (g z)) =
      conj (𝓕 g ξ) := by
    rw [Real.fourier_eq', ← integral_conj]
    congr 1
    funext z
    simp only [smul_eq_mul, map_mul, ← Complex.exp_conj]
    congr 2
    rw [Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  calc
    (∫ z : ℂ, Φ (z, ξ))
        = (∫ z : ℂ, (m ξ * 𝓕 f ξ) *
            (Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) * conj (g z))) := by
              congr 1; funext z; simp only [Φ]; ring
    _ = (m ξ * 𝓕 f ξ) *
          (∫ z : ℂ, Complex.exp (↑(2 * Real.pi * inner ℝ z ξ) * Complex.I) * conj (g z)) :=
            integral_const_mul _ _
    _ = m ξ * 𝓕 f ξ * conj (𝓕 g ξ) := by rw [hconj_int]

/-- **Parseval** for `u` continuous and integrable with integrable `𝓕 u`, and `v` integrable. -/
theorem integral_mul_conj_eq_fourier {u v : ℂ → ℂ} (hu : Continuous u) (hui : Integrable u)
    (hfu : Integrable (𝓕 u)) (hvi : Integrable v) :
    ∫ z, u z * conj (v z) = ∫ ξ, 𝓕 u ξ * conj (𝓕 v ξ) := by
  have hinv := hu.fourierInv_fourier_eq hui hfu
  have h1 : (∫ z : ℂ, u z * conj (v z)) =
      ∫ z : ℂ, (𝓕⁻ (fun ξ => (1 : ℂ) * 𝓕 u ξ) z) * conj (v z) := by
    congr 1; funext z
    have hz : 𝓕⁻ (fun ξ => (1 : ℂ) * 𝓕 u ξ) z = u z := by
      simp only [one_mul]; exact congrFun hinv z
    rw [hz]
  rw [h1, integral_fourierInv_mul_conj' (C := 1) measurable_const (fun _ => by simp) hfu hvi]
  simp

/-! ### Integrating the start: the pairing as a Fourier integral -/

lemma norm_symD_le (h : ℝ) (ξ : ℂ) : ‖symD h ξ‖ ≤ 2 := by
  have h1 := norm_symD_sq_div_two_le h ξ
  have h2 : ‖symD h ξ‖ ^ 2 ≤ 4 := by nlinarith [sq_nonneg (symA h ξ)]
  nlinarith [norm_nonneg (symD h ξ)]

lemma abs_symA_le_one (h : ℝ) (ξ : ℂ) : |symA h ξ| ≤ 1 := by
  have := symA_sq_le_one h ξ
  rw [← sq_le_one_iff_abs_le_one]; exact this

lemma measurable_symA (h : ℝ) : Measurable (symA h) := by unfold symA; fun_prop

lemma measurable_symD (h : ℝ) : Measurable (symD h) := by unfold symD; fun_prop

lemma measurable_bjMult (h : ℝ) (N : ℕ) : Measurable (bjMult h N) := by
  unfold bjMult symD symA; fun_prop

/-- `𝓕 f · conj 𝓕 g` is integrable when `𝓕 f` and `𝓕 g` are (`𝓕 g` is bounded by `∫ ‖g‖`). -/
lemma integrable_fourier_mul_conj {f g : ℂ → ℂ} (hff : Integrable (𝓕 f))
    (hfg : Integrable (𝓕 g)) : Integrable (fun ξ => 𝓕 f ξ * conj (𝓕 g ξ)) :=
  hff.mul_bdd (c := ∫ z, ‖g z‖)
    (Complex.continuous_conj.comp_aestronglyMeasurable hfg.aestronglyMeasurable)
    (Eventually.of_forall fun ξ => by
      rw [RCLike.norm_conj]; exact Real.norm_fourier_le_integral_norm g ξ)

/-- **The integrated Beurling-scheme pairing on the Fourier side** (exact, every `h ≠ 0`, `N`):
`∫ E_z Re(Y_N · conj g(W_N)) dz = Re ∫ κ · bjMult h N ξ · 𝓕 f ξ · conj 𝓕 g ξ dξ`. -/
theorem integral_pathAvg_pair_beurScheme {h : ℝ} (hh : h ≠ 0) (N : ℕ) {f g : ℂ → ℂ}
    (hfc : Continuous f) (hfi : Integrable f) (hff : Integrable (𝓕 f))
    (hgc : Continuous g) (hgi : Integrable g) (hfg : Integrable (𝓕 g)) {K : ℝ}
    (hgK : ∀ z, ‖g z‖ ≤ K) (κ : ℂ) :
    ∫ z, pathAvg N (fun σ => (((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2 *
        conj (g (walkPt h z σ))).re) =
      (∫ ξ, κ * bjMult h N ξ * 𝓕 f ξ * conj (𝓕 g ξ)).re := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  -- the mode functions
  set u : ℕ → ℂ → ℂ := fun j => modeA h (heatIt h f j)
  set v : ℕ → ℂ → ℂ := fun j => modeC h (heatIt h g j)
  have hui : ∀ j, Integrable (u j) := fun j => by
    simp only [u, modeA_eq_fourComb]; exact integrable_fourComb _ _ (integrable_heatIt h hfi j)
  have huc : ∀ j, Continuous (u j) := fun j => by
    simp only [u, modeA_eq_fourComb]; exact continuous_fourComb _ _ (continuous_heatIt h hfc j)
  have hvi : ∀ j, Integrable (v j) := fun j => by
    simp only [v, modeC_eq_fourComb]; exact integrable_fourComb _ _ (integrable_heatIt h hgi j)
  have hvc : ∀ j, Continuous (v j) := fun j => by
    simp only [v, modeC_eq_fourComb]; exact continuous_fourComb _ _ (continuous_heatIt h hgc j)
  have hvb : ∀ j, ∃ C, ∀ z, ‖v j z‖ ≤ C := fun j =>
    ⟨K * ∑ i, ‖stepDir i / (4 * h)‖, fun z => by
      simp only [v, modeC_eq_fourComb]
      exact norm_fourComb_le _ _ (norm_heatIt_le hgK h j) z⟩
  have hfu : ∀ j ξ, 𝓕 (u j) ξ = I * symD h ξ / (2 * h) * (symA h ξ : ℂ) ^ j * 𝓕 f ξ :=
    fun j ξ => fourier_modeA_heatIt hh hfi j ξ
  have hfv : ∀ j ξ, 𝓕 (v j) ξ = I * conj (symD h ξ) / (2 * h) * (symA h ξ : ℂ) ^ j * 𝓕 g ξ :=
    fun j ξ => fourier_modeC_heatIt hh hgi j ξ
  have hW := integrable_fourier_mul_conj hff hfg
  -- the per-term multiplier `symD²/(4h²) symA^{2j}`
  set t : ℕ → ℂ → ℂ := fun j ξ => symD h ξ ^ 2 / 4 * (((symA h ξ ^ 2) ^ j : ℝ) : ℂ)
  have ht_int : ∀ j, Integrable (fun ξ => κ * t j ξ * (𝓕 f ξ * conj (𝓕 g ξ))) := fun j => by
    refine hW.bdd_mul (c := ‖κ‖ * 1) ?_ ?_
    · have : Measurable (fun ξ => κ * t j ξ) := by simp only [t]; unfold symD symA; fun_prop
      exact this.aestronglyMeasurable
    · refine Eventually.of_forall fun ξ => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := norm_bjMult_le h 1 ξ
      simp only [t]
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (sq_nonneg _) j)]
      have hD := norm_symD_le h ξ
      have hA : (symA h ξ ^ 2) ^ j ≤ 1 := pow_le_one₀ (sq_nonneg _) (symA_sq_le_one h ξ)
      have hD2 : ‖symD h ξ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (symD h ξ)]
      simp only [RCLike.norm_ofNat]
      calc ‖symD h ξ‖ ^ 2 / 4 * (symA h ξ ^ 2) ^ j ≤ 1 * 1 :=
            mul_le_mul (by linarith) hA (pow_nonneg (sq_nonneg _) j) (by norm_num)
        _ = 1 := by ring
  -- the integrand of each term
  set F : ℕ → ℂ → ℝ := fun j w => (κ * u j w * conj (v j w)).re
  have hFi : ∀ j, Integrable (F j) := fun j => by
    obtain ⟨C, hC⟩ := hvb j
    have hp : Integrable (fun w => κ * u j w * conj (v j w)) := by
      have := ((hui j).const_mul κ).mul_bdd (c := C)
        (Complex.continuous_conj.comp (hvc j)).aestronglyMeasurable
        (Eventually.of_forall fun z => by simpa using hC z)
      simpa [mul_assoc] using this
    exact hp.re
  have hFint : ∀ j, h ^ 2 * ∫ w, F j w = (∫ ξ, κ * t j ξ * (𝓕 f ξ * conj (𝓕 g ξ))).re := fun j => by
    obtain ⟨C, hC⟩ := hvb j
    have hp : Integrable (fun w => u j w * conj (v j w)) :=
      (hui j).mul_bdd (c := C) (Complex.continuous_conj.comp (hvc j)).aestronglyMeasurable
        (Eventually.of_forall fun z => by simpa using hC z)
    have hfu_int : Integrable (𝓕 (u j)) := by
      have : 𝓕 (u j) = fun ξ => (I * symD h ξ / (2 * h) * (symA h ξ : ℂ) ^ j) * 𝓕 f ξ := by
        funext ξ; exact hfu j ξ
      rw [this]
      refine hff.bdd_mul (c := 1 / |h|) ?_ ?_
      · exact (((measurable_const.mul (measurable_symD h)).div_const _).mul
          ((Complex.measurable_ofReal.comp (measurable_symA h)).pow_const j)).aestronglyMeasurable
      · refine Eventually.of_forall fun ξ => ?_
        rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        simp only [RCLike.norm_ofNat]
        have hA : |symA h ξ| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_symA_le_one h ξ)
        have hD := norm_symD_le h ξ
        have hpos : 0 < |h| := abs_pos.2 hh
        have h3 : ‖symD h ξ‖ * |symA h ξ| ^ j ≤ 2 := by
          nlinarith [norm_nonneg (symD h ξ), pow_nonneg (abs_nonneg (symA h ξ)) j]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpos]
        nlinarith
    have e1 : ∫ w, F j w = (κ * ∫ ξ, 𝓕 (u j) ξ * conj (𝓕 (v j) ξ)).re := by
      rw [← integral_mul_conj_eq_fourier (huc j) (hui j) hfu_int (hvi j), ← integral_const_mul,
        show (∫ a, κ * (u j a * conj (v j a))).re = ∫ a, (κ * (u j a * conj (v j a))).re from
          (integral_re (hp.const_mul κ)).symm]
      simp only [F, mul_assoc]
    rw [e1, ← Complex.re_ofReal_mul, ← integral_const_mul, ← integral_const_mul]
    congr 2
    funext ξ
    rw [hfu, hfv]
    simp only [t, map_mul, map_div₀, map_pow, Complex.conj_I, Complex.conj_conj,
      Complex.conj_ofReal, map_ofNat]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  -- assemble
  have hstart : ∀ m, Integrable (fun z => pathAvg m (fun σ => F (N - m - 1) (walkPt h z σ))) :=
    fun m => integrable_pathAvg_walkPt h m (hFi _)
  calc ∫ z, pathAvg N (fun σ => (((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2 *
        conj (g (walkPt h z σ))).re)
      = ∫ z, h ^ 2 * ∑ m ∈ Finset.range N,
          pathAvg m (fun σ => F (N - m - 1) (walkPt h z σ)) := by
        congr 1; funext z; exact pathAvg_pair_beurScheme_final hh N f g κ z
    _ = h ^ 2 * ∑ m ∈ Finset.range N, ∫ w, F (N - m - 1) w := by
        rw [integral_const_mul, integral_finsetSum _ fun m _ => hstart m]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        exact integral_pathAvg_walkPt h m (hFi _)
    _ = h ^ 2 * ∑ j ∈ Finset.range N, ∫ w, F j w := by
        congr 1
        rw [← Finset.sum_range_reflect (fun j => ∫ w, F j w) N]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show N - m - 1 = N - 1 - m by omega]
    _ = (∫ ξ, κ * bjMult h N ξ * 𝓕 f ξ * conj (𝓕 g ξ)).re := by
        rw [Finset.mul_sum]
        simp only [hFint]
        rw [← Complex.re_sum, ← integral_finsetSum _ fun j _ => ht_int j]
        congr 2
        funext ξ
        simp only [bjMult, t, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

/-! ### The scaling limit `h → 0`, `N h² ≥ T`, `T → ∞` -/

/-- Half the Beurling multiplier, `conj ξ / (2ξ)`. -/
noncomputable def halfMult (ξ : ℂ) : ℂ := conj ξ / (2 * ξ)

lemma norm_halfMult_le (ξ : ℂ) : ‖halfMult ξ‖ ≤ 1 / 2 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [halfMult]
  · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    rw [halfMult, norm_div, norm_mul, Complex.norm_conj, show ‖(2 : ℂ)‖ = 2 by norm_num,
      div_le_iff₀ (by positivity)]
    linarith

lemma measurable_halfMult : Measurable halfMult := by unfold halfMult; fun_prop

lemma norm_bjRatio_le' (h : ℝ) (ξ : ℂ) : ‖bjRatio h ξ‖ ≤ 1 / 2 := by
  rcases (symA_sq_le_one h ξ).lt_or_eq with hlt | heq
  · exact norm_bjRatio_le (sub_pos.2 hlt)
  · simp [bjRatio, heq]

/-- The `h`-dependent part of the error: `‖bjRatio - halfMult‖` at small `hξ`, else `1`. -/
noncomputable def ratioErr (h : ℝ) (ξ : ℂ) : ℝ :=
  if |h * ξ.re| ≤ 1 / 4 ∧ |h * ξ.im| ≤ 1 / 4 then ‖bjRatio h ξ - halfMult ξ‖ else 1

lemma measurable_ratioErr (h : ℝ) : Measurable (ratioErr h) := by
  unfold ratioErr
  refine Measurable.ite ?_ ?_ measurable_const
  · have m1 : Measurable fun ξ : ℂ => |h * ξ.re| := by fun_prop
    have m2 : Measurable fun ξ : ℂ => |h * ξ.im| := by fun_prop
    exact (measurableSet_le m1 measurable_const).inter (measurableSet_le m2 measurable_const)
  · unfold bjRatio halfMult symD symA; fun_prop

lemma ratioErr_nonneg (h : ℝ) (ξ : ℂ) : 0 ≤ ratioErr h ξ := by
  unfold ratioErr; split_ifs <;> positivity

lemma ratioErr_le_one (h : ℝ) (ξ : ℂ) : ratioErr h ξ ≤ 1 := by
  unfold ratioErr
  split_ifs
  · refine (norm_sub_le _ _).trans ?_
    linarith [norm_bjRatio_le' h ξ, norm_halfMult_le ξ]
  · exact le_rfl

/-- **Pointwise error split**: `‖bjMult h N ξ - conj ξ/(2ξ)‖ ≤ ratioErr h ξ + exp(-8 N h² |ξ|²)/2`
for `h ≠ 0`, `ξ ≠ 0`. -/
lemma norm_bjMult_sub_halfMult_le {h : ℝ} (hh : h ≠ 0) {ξ : ℂ} (hξ : ξ ≠ 0) (N : ℕ) :
    ‖bjMult h N ξ - halfMult ξ‖ ≤
      ratioErr h ξ + Real.exp (-8 * (N * h ^ 2 * ‖ξ‖ ^ 2)) / 2 := by
  unfold ratioErr
  split_ifs with hs
  · obtain ⟨h1, h2⟩ := hs
    have hpos : 0 < 1 - symA h ξ ^ 2 := by
      have := one_sub_symA_sq_ge h1 h2
      have : 0 < h ^ 2 * ‖ξ‖ ^ 2 := by
        have := norm_pos_iff.2 hξ; positivity
      linarith
    have hx := symA_sq_pow_le_exp h1 h2 N
    have hx0 : 0 ≤ (symA h ξ ^ 2) ^ N := pow_nonneg (sq_nonneg _) N
    rw [bjMult_eq hpos.ne' N]
    have e : bjRatio h ξ * ((1 - (symA h ξ ^ 2) ^ N : ℝ) : ℂ) - halfMult ξ =
        (bjRatio h ξ - halfMult ξ) - bjRatio h ξ * (((symA h ξ ^ 2) ^ N : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
    have := norm_bjRatio_le hpos
    nlinarith [norm_nonneg (bjRatio h ξ)]
  · refine (norm_sub_le _ _).trans ?_
    linarith [norm_bjMult_le h N ξ, norm_halfMult_le ξ,
      Real.exp_pos (-8 * (N * h ^ 2 * ‖ξ‖ ^ 2))]

lemma tendsto_ratioErr {ξ : ℂ} (hξ : ξ ≠ 0) :
    Tendsto (fun h => ratioErr h ξ) (𝓝[≠] 0) (𝓝 0) := by
  set m := |ξ.re| + |ξ.im| + 1
  have hm : 0 < m := by positivity
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ratioErr h ξ = ‖bjRatio h ξ - halfMult ξ‖ := by
    have hb : Metric.ball (0 : ℝ) (1 / (4 * m)) ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by positivity))
    filter_upwards [hb] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hk : ∀ c : ℝ, |c| ≤ m → |h * c| ≤ 1 / 4 := fun c hc => by
      rw [abs_mul]
      calc |h| * |c| ≤ 1 / (4 * m) * m := mul_le_mul hh.le hc (abs_nonneg _) (by positivity)
        _ = 1 / 4 := by field_simp
    have h1 := hk ξ.re (by simp only [m]; linarith [abs_nonneg ξ.im])
    have h2 := hk ξ.im (by simp only [m]; linarith [abs_nonneg ξ.re])
    rw [ratioErr, ite_eq_left_iff.2 fun hn => absurd ⟨h1, h2⟩ hn]
  have hlim : Tendsto (fun h => ‖bjRatio h ξ - halfMult ξ‖) (𝓝[≠] 0) (𝓝 0) := by
    have := ((tendsto_bjRatio hξ).sub_const (halfMult ξ)).norm
    simpa [halfMult] using this
  exact hlim.congr' (hev.mono fun h e => e.symm)

/-- **Dominated convergence for the multiplier.** For integrable `w` and `ε > 0` there are
`T₀ ≥ 0` and `δ > 0` such that `‖∫ bjMult h N ξ · w ξ - ∫ (conj ξ/(2ξ)) · w ξ‖ ≤ ε` whenever
`0 < |h| ≤ δ` and `T₀ ≤ N h²`. -/
theorem integral_bjMult_close {w : ℂ → ℂ} (hw : Integrable w) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ∀ N : ℕ, T₀ ≤ N * h ^ 2 →
      ‖(∫ ξ, bjMult h N ξ * w ξ) - ∫ ξ, halfMult ξ * w ξ‖ ≤ ε := by
  -- DCT in `h`
  have hD1 : Tendsto (fun h => ∫ ξ, ratioErr h ξ * ‖w ξ‖) (𝓝[≠] 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[≠] (0 : ℝ))
      (F := fun h ξ => ratioErr h ξ * ‖w ξ‖) (f := fun _ => (0 : ℝ)) (fun ξ => ‖w ξ‖)
      (Eventually.of_forall fun h =>
        (measurable_ratioErr h).aestronglyMeasurable.mul hw.norm.aestronglyMeasurable)
      (Eventually.of_forall fun h => Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ratioErr_nonneg h ξ) (norm_nonneg _))]
        nlinarith [ratioErr_le_one h ξ, norm_nonneg (w ξ)])
      hw.norm
      (by
        filter_upwards [Measure.ae_ne volume 0] with ξ hξ
        simpa using (tendsto_ratioErr hξ).mul_const ‖w ξ‖)
    simpa using this
  -- DCT in `T`
  have hD2 : Tendsto (fun T : ℝ => ∫ ξ, Real.exp (-8 * (T * ‖ξ‖ ^ 2)) / 2 * ‖w ξ‖) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (F := fun T ξ => Real.exp (-8 * (T * ‖ξ‖ ^ 2)) / 2 * ‖w ξ‖) (f := fun _ => (0 : ℝ))
      (fun ξ => ‖w ξ‖)
      (Eventually.of_forall fun T =>
        ((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul
          hw.norm.aestronglyMeasurable)
      ((eventually_ge_atTop 0).mono fun T hT => Eventually.of_forall fun ξ => by
        have he : Real.exp (-8 * (T * ‖ξ‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
          have := mul_nonneg hT (sq_nonneg ‖ξ‖); linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [norm_nonneg (w ξ), Real.exp_pos (-8 * (T * ‖ξ‖ ^ 2))])
      hw.norm
      (by
        filter_upwards [Measure.ae_ne volume 0] with ξ hξ
        have hc : 0 < ‖ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ; positivity
        have h1 : Tendsto (fun T : ℝ => -8 * (T * ‖ξ‖ ^ 2)) atTop atBot := by
          have := tendsto_neg_atTop_atBot.comp
            (tendsto_id.atTop_mul_const (by positivity : 0 < 8 * ‖ξ‖ ^ 2))
          refine this.congr fun T => ?_
          simp only [Function.comp_apply, id]; ring
        have h2 := ((Real.tendsto_exp_atBot.comp h1).div_const 2).mul_const ‖w ξ‖
        simpa using h2)
    simpa using this
  -- choose `T₀`, then `δ`
  obtain ⟨T₀, hT₀⟩ := (hD2.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop 0) |>.exists
  obtain ⟨δ₁, hδ₁, H⟩ := Metric.tendsto_nhdsWithin_nhds.1 hD1 (ε / 2) (half_pos hε)
  refine ⟨T₀, hT₀.2, δ₁ / 2, half_pos hδ₁, fun h hh hhδ N hN => ?_⟩
  have hR : ∫ ξ, ratioErr h ξ * ‖w ξ‖ < ε / 2 := by
    have := H (x := h) hh (by rw [Real.dist_eq, sub_zero]; linarith)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hiB : Integrable (fun ξ => bjMult h N ξ * w ξ) :=
    hw.bdd_mul (c := 1 / 2) (measurable_bjMult h N).aestronglyMeasurable
      (Eventually.of_forall fun ξ => norm_bjMult_le h N ξ)
  have hiH : Integrable (fun ξ => halfMult ξ * w ξ) :=
    hw.bdd_mul (c := 1 / 2) measurable_halfMult.aestronglyMeasurable
      (Eventually.of_forall fun ξ => norm_halfMult_le ξ)
  have hi1 : Integrable (fun ξ => ratioErr h ξ * ‖w ξ‖) :=
    hw.norm.bdd_mul (c := 1) (measurable_ratioErr h).aestronglyMeasurable
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ratioErr_nonneg h ξ)]; exact ratioErr_le_one h ξ)
  have hi2 : Integrable (fun ξ => Real.exp (-8 * (T₀ * ‖ξ‖ ^ 2)) / 2 * ‖w ξ‖) :=
    hw.norm.bdd_mul (c := 1) ((Continuous.measurable (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by
        have he : Real.exp (-8 * (T₀ * ‖ξ‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
          have := mul_nonneg hT₀.2 (sq_nonneg ‖ξ‖); linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith)
  rw [← integral_sub hiB hiH]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ ξ, ‖bjMult h N ξ * w ξ - halfMult ξ * w ξ‖
      ≤ ∫ ξ, (ratioErr h ξ * ‖w ξ‖ + Real.exp (-8 * (T₀ * ‖ξ‖ ^ 2)) / 2 * ‖w ξ‖) := by
        refine integral_mono_ae (hiB.sub hiH).norm (hi1.add hi2) ?_
        filter_upwards [Measure.ae_ne volume 0] with ξ hξ
        rw [← sub_mul, norm_mul, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (norm_bjMult_sub_halfMult_le hh hξ N).trans ?_
        have : -8 * (N * h ^ 2 * ‖ξ‖ ^ 2) ≤ -8 * (T₀ * ‖ξ‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_right hN (sq_nonneg ‖ξ‖); linarith
        have := Real.exp_le_exp.2 this
        linarith
    _ = (∫ ξ, ratioErr h ξ * ‖w ξ‖) + ∫ ξ, Real.exp (-8 * (T₀ * ‖ξ‖ ^ 2)) / 2 * ‖w ξ‖ :=
        integral_add hi1 hi2
    _ ≤ ε := by linarith [hT₀.1]

/-- **The integrated discrete pairing converges to half the Beurling pairing.** For `f, g`
continuous and integrable with integrable Fourier transforms (`g` bounded), and `ε > 0`, there are
`T₀ ≥ 0` and `δ > 0` such that for `0 < |h| ≤ δ` and `T₀ ≤ N h²`,
`|∫ E_z Re(Y_N · conj g(W_N)) dz - Re ((κ/2) ∫ (conj ξ/ξ) · 𝓕f ξ · conj 𝓕g ξ dξ)| ≤ ε`. -/
theorem integral_pathAvg_pair_beurScheme_close {f g : ℂ → ℂ}
    (hfc : Continuous f) (hfi : Integrable f) (hff : Integrable (𝓕 f))
    (hgc : Continuous g) (hgi : Integrable g) (hfg : Integrable (𝓕 g)) {K : ℝ}
    (hgK : ∀ z, ‖g z‖ ≤ K) (κ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ∀ N : ℕ, T₀ ≤ N * h ^ 2 →
      |(∫ z, pathAvg N (fun σ => (((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2 *
          conj (g (walkPt h z σ))).re)) -
        (κ / 2 * ∫ ξ, conj ξ / ξ * 𝓕 f ξ * conj (𝓕 g ξ)).re| ≤ ε := by
  have hw : Integrable (fun ξ => κ * (𝓕 f ξ * conj (𝓕 g ξ))) :=
    (integrable_fourier_mul_conj hff hfg).const_mul κ
  obtain ⟨T₀, hT₀, δ, hδ, H⟩ := integral_bjMult_close hw hε
  refine ⟨T₀, hT₀, δ, hδ, fun h hh hhδ N hN => ?_⟩
  rw [integral_pathAvg_pair_beurScheme hh N hfc hfi hff hgc hgi hfg hgK κ, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq_of_le ?_ (H h hh hhδ N hN))
  congr 1
  congr 1
  · congr 1; funext ξ; ring
  · rw [← integral_const_mul]; congr 1; funext ξ; simp only [halfMult]; ring

end MathlibExt.Probability.Martingale.BurkholderConformal
