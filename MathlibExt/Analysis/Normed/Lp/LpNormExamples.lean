/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Order

/-!
# Examples about Lp norms

For $0<p<1$ the expression $(\sum|a_i|^p)^{1/p}$ violates the triangle inequality on two standard
basis vectors. The sequences with no zero term do not form an open subset of $\ell^p$, because
a small term can be replaced by zero. The triangle inequality for the integral of absolute values
is an equality exactly when $f\bar g$ is a nonnegative real number almost everywhere; for real
functions this says that $f$ and $g$ have the same sign almost everywhere.
-/

public section

open MeasureTheory Filter ComplexConjugate
open scoped ENNReal ComplexOrder

namespace LpNormExamples

/-- **The p-th power sum with p below one violates the triangle inequality.** Let $n\ge2$ and
$0<p<1$, and for $a\in\mathbb F^n$ put $N(a)=\bigl(\sum_i|a_i|^p\bigr)^{1/p}$, where
$\mathbb F$ is $\mathbb R$ or $\mathbb C$. Then $N(a+b)\le N(a)+N(b)$ fails for some $a,b$, so
$N$ is not a norm on $\mathbb F^n$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7B, Exercise 1, p. 208,
https://measure.axler.net/. -/
theorem not_triangle_rpow_sum {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ∀ a b : Fin n → 𝕜, (∑ i, ‖(a + b) i‖ ^ p) ^ (1 / p) ≤
      (∑ i, ‖a i‖ ^ p) ^ (1 / p) + (∑ i, ‖b i‖ ^ p) ^ (1 / p) := by
  intro h
  have i0 : Fin n := ⟨0, by omega⟩
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  have hne : e0 ≠ e1 := by simp [e0, e1, Fin.ext_iff]
  have h := h (Pi.single e0 1) (Pi.single e1 1)
  have hsum1 : ∀ e : Fin n, ∑ i, ‖(Pi.single e (1 : 𝕜) : Fin n → 𝕜) i‖ ^ p = 1 := by
    intro e
    rw [Finset.sum_eq_single e (fun j _ hj ↦ by
      rw [Pi.single_eq_of_ne hj, norm_zero, Real.zero_rpow hp0.ne']) (by simp)]
    simp
  have hsum2 : ∑ i, ‖(Pi.single e0 (1 : 𝕜) + Pi.single e1 1 : Fin n → 𝕜) i‖ ^ p = 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e1),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e0⟩)]
    rw [Finset.sum_eq_zero (fun j hj ↦ by
      obtain ⟨hj0, hj1, -⟩ : j ≠ e0 ∧ j ≠ e1 ∧ _ := by
        simp only [Finset.mem_erase] at hj; exact ⟨hj.1, hj.2.1, hj.2.2⟩
      rw [Pi.add_apply, Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1, add_zero, norm_zero,
        Real.zero_rpow hp0.ne'])]
    simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
    norm_num
  rw [hsum1, hsum1, hsum2, Real.one_rpow] at h
  -- `2 ^ (1 / p) > 2` because `1 / p > 1`
  have hgt : (2 : ℝ) ^ (1 : ℝ) < 2 ^ (1 / p) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by rw [lt_div_iff₀ hp0]; linarith)
  rw [Real.rpow_one] at hgt
  linarith

/-- **Sequences with no zero term are not an open subset of ℓ^p.** Let $\mathbb F$ be $\mathbb R$ or
$\mathbb C$. For $1\le p\le\infty$, the set of $(a_1,a_2,\dots)\in\ell^p$ with entries in
$\mathbb F$ and $a_k\ne0$ for every $k$ is not open in $\ell^p$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7B, Exercise 11,
p. 208, https://measure.axler.net/. -/
theorem not_isOpen_setOf_forall_ne_zero {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ¬ IsOpen {a : lp (fun _ : ℕ ↦ 𝕜) p | ∀ k, a k ≠ 0} := by
  have hp : 0 < p := lt_of_lt_of_le one_pos (Fact.out : 1 ≤ p)
  -- the geometric sequence `2⁻ᵏ` lies in `ℓ^p` and has no zero term
  have hnorm : ∀ k : ℕ, ‖((((1 : ℝ) / 2) ^ k : ℝ) : 𝕜)‖ = ((1 : ℝ) / 2) ^ k := fun k ↦ by
    rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
  have hmem : Memℓp (fun k : ℕ ↦ ((((1 : ℝ) / 2) ^ k : ℝ) : 𝕜)) p := by
    rcases eq_or_ne p ∞ with rfl | hpt
    · refine memℓp_infty ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [hnorm]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
      refine memℓp_gen ?_
      have : (fun k : ℕ ↦ ‖((((1 : ℝ) / 2) ^ k : ℝ) : 𝕜)‖ ^ p.toReal) =
          fun k ↦ (((1 : ℝ) / 2) ^ p.toReal) ^ k := by
        funext k
        rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [this]
      refine summable_geometric_of_lt_one (by positivity) ?_
      exact Real.rpow_lt_one (by norm_num) (by norm_num) hpr
  let a : lp (fun _ : ℕ ↦ 𝕜) p := ⟨_, hmem⟩
  intro hopen
  have ha : a ∈ {a : lp (fun _ : ℕ ↦ 𝕜) p | ∀ k, a k ≠ 0} := fun k ↦ by
    change ((((1 : ℝ) / 2) ^ k : ℝ) : 𝕜) ≠ 0
    exact_mod_cast (by positivity : ((1 : ℝ) / 2) ^ k ≠ 0)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen a ha
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
  -- remove the `k`-th term
  let b : lp (fun _ : ℕ ↦ 𝕜) p := a - lp.single p k ((((1 : ℝ) / 2) ^ k : ℝ) : 𝕜)
  have hb : b ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, dist_eq_norm, show b - a = -lp.single p k ((((1 : ℝ) / 2) ^ k : ℝ) : 𝕜)
      by simp [b], norm_neg, lp.norm_single hp, hnorm]
    exact hk
  apply hball hb k
  have hbk : b k = a k - (lp.single p k ((((1 : ℝ) / 2) ^ k : ℝ) : 𝕜) : ∀ _ : ℕ, 𝕜) k := rfl
  rw [hbk, lp.single_apply_self]
  change ((((1 : ℝ) / 2) ^ k : ℝ) : 𝕜) - ((((1 : ℝ) / 2) ^ k : ℝ) : 𝕜) = 0
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Equality in the L¹ triangle inequality for real functions.** Let $\mu$ be a measure and
$f,g$ integrable real-valued functions. Then
$\int|f+g|\,d\mu=\int|f|\,d\mu+\int|g|\,d\mu$ if and only if $f(x)g(x)\ge0$ for almost every
$x$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7A, Exercise 21, p. 201,
https://measure.axler.net/; this is the real case, where $f\bar g=fg$. -/
theorem integral_abs_add_eq_iff {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, |f x + g x| ∂μ = ∫ x, |f x| ∂μ + ∫ x, |g x| ∂μ ↔ ∀ᵐ x ∂μ, 0 ≤ f x * g x := by
  have hint : Integrable (fun x ↦ |f x| + |g x| - |f x + g x|) μ :=
    (hf.abs.add hg.abs).sub (hf.add hg).abs
  have hnn : 0 ≤ fun x ↦ |f x| + |g x| - |f x + g x| := fun x ↦ by
    simp only [Pi.zero_apply, sub_nonneg]; exact abs_add_le _ _
  have hsplit : ∫ x, (|f x| + |g x| - |f x + g x|) ∂μ =
      ∫ x, |f x| ∂μ + ∫ x, |g x| ∂μ - ∫ x, |f x + g x| ∂μ := by
    rw [integral_sub (f := fun x ↦ |f x| + |g x|) (g := fun x ↦ |f x + g x|)
      (hf.abs.add hg.abs) (hf.add hg).abs, integral_add hf.abs hg.abs]
  constructor
  · intro h
    have h0 : ∫ x, (|f x| + |g x| - |f x + g x|) ∂μ = 0 := by rw [hsplit, h]; ring
    rw [integral_eq_zero_iff_of_nonneg hnn hint] at h0
    filter_upwards [h0] with x hx
    simp only [Pi.zero_apply, sub_eq_zero] at hx
    have := abs_add_eq_add_abs_iff (f x) (g x) |>.mp hx.symm
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_nonneg h1 h2
    · exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · intro h
    have h0 : (fun x ↦ |f x| + |g x| - |f x + g x|) =ᵐ[μ] 0 := by
      filter_upwards [h] with x hx
      simp only [Pi.zero_apply, sub_eq_zero]
      rcases mul_nonneg_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ((abs_add_eq_add_abs_iff _ _).mpr (Or.inl ⟨h1, h2⟩)).symm
      · exact ((abs_add_eq_add_abs_iff _ _).mpr (Or.inr ⟨h1, h2⟩)).symm
    have := integral_congr_ae h0
    simp only [Pi.zero_apply, integral_zero] at this
    rw [hsplit] at this
    linarith

private theorem norm_add_eq_iff_nonneg_mul_conj (a b : ℂ) :
    ‖a + b‖ = ‖a‖ + ‖b‖ ↔ 0 ≤ a * conj b := by
  have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  have hn : ‖a * conj b‖ = ‖a‖ * ‖b‖ := by rw [norm_mul, Complex.norm_conj]
  rw [← Complex.re_eq_norm, hn]
  constructor
  · intro h
    have : ‖a + b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by rw [h]
    nlinarith
  · intro h
    have h2 : ‖a + b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by rw [h1, h]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h2

/-- **Equality in the L¹ triangle inequality for complex functions.** Let $\mu$ be a measure and
$f,g$ integrable complex-valued functions. Then
$\int|f+g|\,d\mu=\int|f|\,d\mu+\int|g|\,d\mu$ if and only if $f(x)\overline{g(x)}$ is a
nonnegative real number for almost every $x$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7A, Exercise 21, p. 201,
https://measure.axler.net/. -/
theorem integral_norm_add_eq_iff {f g : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, ‖f x + g x‖ ∂μ = ∫ x, ‖f x‖ ∂μ + ∫ x, ‖g x‖ ∂μ ↔
      ∀ᵐ x ∂μ, 0 ≤ f x * conj (g x) := by
  have hint : Integrable (fun x ↦ ‖f x‖ + ‖g x‖ - ‖f x + g x‖) μ :=
    (hf.norm.add hg.norm).sub (hf.add hg).norm
  have hnn : 0 ≤ fun x ↦ ‖f x‖ + ‖g x‖ - ‖f x + g x‖ := fun x ↦ by
    simp only [Pi.zero_apply, sub_nonneg]; exact norm_add_le _ _
  have hsplit : ∫ x, (‖f x‖ + ‖g x‖ - ‖f x + g x‖) ∂μ =
      ∫ x, ‖f x‖ ∂μ + ∫ x, ‖g x‖ ∂μ - ∫ x, ‖f x + g x‖ ∂μ := by
    rw [integral_sub (f := fun x ↦ ‖f x‖ + ‖g x‖) (g := fun x ↦ ‖f x + g x‖)
      (hf.norm.add hg.norm) (hf.add hg).norm, integral_add hf.norm hg.norm]
  constructor
  · intro h
    have h0 : ∫ x, (‖f x‖ + ‖g x‖ - ‖f x + g x‖) ∂μ = 0 := by rw [hsplit, h]; ring
    rw [integral_eq_zero_iff_of_nonneg hnn hint] at h0
    filter_upwards [h0] with x hx
    simp only [Pi.zero_apply, sub_eq_zero] at hx
    exact (norm_add_eq_iff_nonneg_mul_conj _ _).mp hx.symm
  · intro h
    have h0 : (fun x ↦ ‖f x‖ + ‖g x‖ - ‖f x + g x‖) =ᵐ[μ] 0 := by
      filter_upwards [h] with x hx
      simp only [Pi.zero_apply, sub_eq_zero]
      exact ((norm_add_eq_iff_nonneg_mul_conj _ _).mpr hx).symm
    have := integral_congr_ae h0
    simp only [Pi.zero_apply, integral_zero] at this
    rw [hsplit] at this
    linarith

end LpNormExamples
