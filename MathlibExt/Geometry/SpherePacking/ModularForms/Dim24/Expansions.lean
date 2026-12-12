/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.ExpansionsTheta

/-!
# Asymptotics with remainder of the kernels `φ` and `ψ` of the 24-dimensional magic function

We prove the cusp asymptotics of the kernels of Cohn, Kumar, Miller, Radchenko and Viazovska
[CKMRV] used to show that their eigenfunctions `a` and `b` are Schwartz functions and to compute
their Laplace-type integral representations. Throughout `q = e^{2πiz}`.

For `Im z > 1/2`:

* `norm_φ₂₄_le`: `φ(z) = O(e^{-2π Im z})` ((2.1), giving (2.4));
* `norm_φ₂₄₁_sub_main_le`: `φ₁(z) = (i/π)(725760 q⁻¹ + 113218560) + O(e^{-2π Im z})`;
* `norm_φ₂₄₂_sub_main_le`: `φ₂(z) = π⁻²(864 q⁻² + 2218752 q⁻¹ + 223140096) + O(e^{-2π Im z})`;
* `norm_φ₂₄₁_le`, `norm_φ₂₄₂_le`: `φ₁(z) = O(e^{2π Im z})`, `φ₂(z) = O(e^{4π Im z})`;
* `norm_ψS₂₄_le`: `ψ_S(z) = O(e^{-π Im z})` ((3.2));
* `norm_ψI₂₄_sub_main_le`: `ψ_I(z) = 2 q⁻² - 464 q⁻¹ + 172128 + O(e^{-π Im z})` ((3.1));
* `norm_ψI₂₄_le`, `norm_ψT₂₄_le`: `ψ_I(z), ψ_T(z) = O(e^{4π Im z})`;
* `norm_φ₂₄''_le`, `norm_φ₂₄₁''_le`, `norm_φ₂₄₂''_le`, `norm_ψS₂₄'_le`, `norm_ψI₂₄'_le`,
  `norm_ψT₂₄'_le`: the same bounds for the extensions to `ℂ`.

On the imaginary axis:

* `exists_bound_t10_phi_sub_p`: `t¹⁰ φ(i/t) = p(t) + O(t² e^{-2πt})` for `t ≥ 1` (2.9), with
  `p = p₂₄`;
* `exists_bound_t10_phi_I_div`: `t¹⁰ φ(i/t) = O(e^{4πt})` for `t ≥ 1` (2.3);
* `exists_bound_phi_I_div_small`: `φ(i/t) = O(e^{-2π/t})` for `0 < t < 2` (2.4);
* `exists_bound_psiI_sub_main`: `ψ_I(it) = 2 e^{4πt} - 464 e^{2πt} + 172128 + O(e^{-πt})` for
  `t ≥ 1` [CKMRV, p. 10];
* `exists_bound_psiI_I_mul`: `ψ_I(it) = O(e^{4πt})` for `t ≥ 1` (3.3);
* `exists_bound_psiI_I_mul_small`: `ψ_I(it) = O(t¹⁰ e^{-π/t})` for `0 < t < 2` (3.4);
* `exists_bound_psiS_I_mul`: `ψ_S(it) = O(e^{-πt})` for `t ≥ 1`.

## Main definitions

* `p₂₄`: the polynomial-exponential main term `p(t)` of [CKMRV, (2.9)].

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Sections 2 and 3.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open ModularForm (E₄ E₆)
open EisensteinSeries

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.Quasimodular
  MathlibExt.ThetaConstants
open MathlibExt.QSeries
open UpperHalfPlane hiding I
open Complex

open scoped Real

noncomputable section

/-! ### Division by `Δ²` -/

/-- If `N - (Δ/q)² M = O(‖w‖ ^ k)` on `Im z > 1/2`, then
`N/Δ² - M/q² = O(‖w‖ ^ k / ‖q‖²)` there. -/
private lemma exists_bound_div_Δ_sq_sub {w N M : ℍ → ℂ} {k : ℕ}
    (h : ApproxOn cuspRegion w (fun z => N z - (Δ z / nomeQ z) ^ 2 * M z) 0 k) :
    ∃ C, ∀ z ∈ cuspRegion,
      ‖N z / Δ z ^ 2 - M z / nomeQ z ^ 2‖ ≤ C * (‖w z‖ ^ k / ‖nomeQ z‖ ^ 2) := by
  obtain ⟨C, hC⟩ := h.norm_le
  obtain ⟨c, hc, hΔ⟩ := exists_lower_bound_norm_Δ_div_cexp
  refine ⟨|C| / c ^ 2, fun z hz => ?_⟩
  have hq : nomeQ z ≠ 0 := nomeQ_ne_zero z
  have hq0 : 0 < ‖nomeQ z‖ := norm_pos_iff.mpr hq
  set D := Δ z / nomeQ z with hDdef
  have hD : c ≤ ‖D‖ := hΔ z hz
  have hD0' : 0 < ‖D‖ := hc.trans_le hD
  have hD0 : D ≠ 0 := norm_pos_iff.mp hD0'
  have hΔeq : Δ z = nomeQ z * D := by rw [hDdef]; field_simp
  have key : N z / Δ z ^ 2 - M z / nomeQ z ^ 2 =
      (N z - D ^ 2 * M z) / (nomeQ z ^ 2 * D ^ 2) := by
    rw [hΔeq]; field_simp
  have hC' : ‖N z - D ^ 2 * M z‖ ≤ |C| * ‖w z‖ ^ k :=
    (hC z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  rw [key, norm_div, norm_mul, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
  calc ‖N z - D ^ 2 * M z‖ ≤ |C| * ‖w z‖ ^ k := hC'
    _ = |C| / c ^ 2 * (‖w z‖ ^ k / ‖nomeQ z‖ ^ 2) * (‖nomeQ z‖ ^ 2 * c ^ 2) := by
        field_simp
    _ ≤ |C| / c ^ 2 * (‖w z‖ ^ k / ‖nomeQ z‖ ^ 2) * (‖nomeQ z‖ ^ 2 * ‖D‖ ^ 2) := by
        gcongr

/-- If `N = O(‖w‖ ^ k)` on `Im z > 1/2`, then `N/Δ² = O(‖w‖ ^ k / ‖q‖²)` there. -/
private lemma exists_bound_div_Δ_sq {w N : ℍ → ℂ} {k : ℕ} (h : ApproxOn cuspRegion w N 0 k) :
    ∃ C, ∀ z ∈ cuspRegion, ‖N z / Δ z ^ 2‖ ≤ C * (‖w z‖ ^ k / ‖nomeQ z‖ ^ 2) := by
  obtain ⟨C, hC⟩ := exists_bound_div_Δ_sq_sub (M := fun _ => 0) (h.congr fun z _ => by ring)
  exact ⟨C, fun z hz => by simpa using hC z hz⟩

private lemma norm_nomeQ_pow_div (z : ℍ) :
    ‖nomeQ z‖ ^ 3 / ‖nomeQ z‖ ^ 2 = Real.exp (-2 * π * z.im) := by
  have h0 : 0 < ‖nomeQ z‖ := norm_pos_iff.mpr (nomeQ_ne_zero z)
  rw [← norm_nomeQ]
  field_simp

private lemma norm_nomeR_pow_div (z : ℍ) :
    ‖nomeR z‖ ^ 5 / ‖nomeQ z‖ ^ 2 = Real.exp (-π * z.im) := by
  have h0 : 0 < ‖nomeR z‖ := norm_pos_iff.mpr (nomeR_ne_zero z)
  rw [nomeQ_eq_nomeR_sq, norm_pow, ← norm_nomeR]
  field_simp

private lemma inv_norm_nomeQ (z : ℍ) : ‖nomeQ z‖⁻¹ = Real.exp (2 * π * z.im) := by
  rw [norm_nomeQ, ← Real.exp_neg]
  congr 1
  ring

/-! ### The kernel `φ` and the functions `φ₁`, `φ₂` -/

/-- Exponential decay of `φ` at the cusp [CKMRV, (2.1)]: `‖φ(z)‖ ≤ C e^{-2π Im z}` for
`Im z > 1/2`. This gives [CKMRV, (2.4)]. -/
private theorem norm_φ₂₄_le :
    ∃ C, ∀ z : ℍ, 1 / 2 < z.im → ‖φ₂₄ z‖ ≤ C * Real.exp (-2 * π * z.im) := by
  obtain ⟨C, hC⟩ := approxOn_F₂₄.norm_le
  obtain ⟨C', hC'⟩ := norm_div_Δ_sq_le (f := fun z => -F₂₄ z) (C := C) (n := 3) fun z hz => by
    rw [norm_neg]
    calc ‖F₂₄ z‖ ≤ C * ‖nomeQ z‖ ^ 3 := hC z hz
      _ = C * Real.exp (-2 * π * 3 * z.im) := by
          rw [norm_nomeQ, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  refine ⟨C', fun z hz => ?_⟩
  rw [φ₂₄_eq_neg_F₂₄_div]
  calc ‖-F₂₄ z / Δ z ^ 2‖ ≤ C' * Real.exp (-2 * π * (3 - 2) * z.im) := hC' z hz
    _ = C' * Real.exp (-2 * π * z.im) := by norm_num

private lemma φ₂₄₂_eq (z : ℍ) :
    φ₂₄₂ z = 36 / π ^ 2 * ((49 * E₄ z ^ 3 - 25 * E₆ z ^ 2) / Δ z ^ 2) := by
  have hΔ : Δ z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold φ₂₄₂
  field_simp
  ring

private lemma φ₂₄₁_eq (z : ℍ) :
    φ₂₄₁ z = I / π *
      ((-288 * E₆ z * E₄ z ^ 2 + 12 * E2 z * (49 * E₄ z ^ 3 - 25 * E₆ z ^ 2)) / Δ z ^ 2) := by
  have hΔ : Δ z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold φ₂₄₁
  field_simp
  ring

/-- The `q`-expansion of `φ₂` with remainder [CKMRV, (2.2)]: for `Im z > 1/2`,
`‖φ₂(z) - π⁻² (864 q⁻² + 2218752 q⁻¹ + 223140096)‖ ≤ C e^{-2π Im z}`, where `q = e^{2πiz}`. -/
private theorem norm_φ₂₄₂_sub_main_le :
    ∃ C, ∀ z : ℍ, 1 / 2 < z.im →
      ‖φ₂₄₂ z - (864 / nomeQ z ^ 2 + 2218752 / nomeQ z + 223140096) / π ^ 2‖ ≤
        C * Real.exp (-2 * π * z.im) := by
  obtain ⟨C, hC⟩ := exists_bound_div_Δ_sq_sub approxOn_num_φ₂₄₂
  refine ⟨36 / π ^ 2 * C, fun z hz => ?_⟩
  have hq : nomeQ z ≠ 0 := nomeQ_ne_zero z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have heq : φ₂₄₂ z - (864 / nomeQ z ^ 2 + 2218752 / nomeQ z + 223140096) / π ^ 2 =
      36 / π ^ 2 * ((49 * E₄ z ^ 3 - 25 * E₆ z ^ 2) / Δ z ^ 2 -
        (24 + 61632 * nomeQ z + 6198336 * nomeQ z ^ 2) / nomeQ z ^ 2) := by
    rw [φ₂₄₂_eq]; field_simp; ring
  rw [heq, norm_mul, ← norm_nomeQ_pow_div, mul_assoc (36 / π ^ 2) C]
  have hn : ‖(36 : ℂ) / π ^ 2‖ = 36 / π ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
  rw [hn]
  exact mul_le_mul_of_nonneg_left (hC z hz) (by positivity)

/-- The `q`-expansion of `φ₁` with remainder [CKMRV, (2.2)]: for `Im z > 1/2`,
`‖φ₁(z) - (i/π)(725760 q⁻¹ + 113218560)‖ ≤ C e^{-2π Im z}`, where `q = e^{2πiz}`. -/
private theorem norm_φ₂₄₁_sub_main_le :
    ∃ C, ∀ z : ℍ, 1 / 2 < z.im →
      ‖φ₂₄₁ z - I / π * (725760 / nomeQ z + 113218560)‖ ≤ C * Real.exp (-2 * π * z.im) := by
  obtain ⟨C, hC⟩ := exists_bound_div_Δ_sq_sub approxOn_num_φ₂₄₁
  refine ⟨1 / π * C, fun z hz => ?_⟩
  have hq : nomeQ z ≠ 0 := nomeQ_ne_zero z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have heq : φ₂₄₁ z - I / π * (725760 / nomeQ z + 113218560) =
      I / π * ((-288 * E₆ z * E₄ z ^ 2 + 12 * E2 z * (49 * E₄ z ^ 3 - 25 * E₆ z ^ 2)) /
        Δ z ^ 2 - (725760 * nomeQ z + 113218560 * nomeQ z ^ 2) / nomeQ z ^ 2) := by
    rw [φ₂₄₁_eq]; field_simp
  rw [heq, norm_mul, ← norm_nomeQ_pow_div, mul_assoc (1 / π) C]
  have hn : ‖I / (π : ℂ)‖ = 1 / π := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hn]
  exact mul_le_mul_of_nonneg_left (hC z hz) (by positivity)

private lemma mul_exp_le_abs {C x : ℝ} (hx : x ≤ 0) : C * Real.exp x ≤ |C| :=
  (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos x).le).trans
    (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.mpr hx))

/-- Growth of a function at the cusp from a main term bounded by `K/‖q‖ᵐ` and a bounded
remainder. -/
private lemma norm_le_of_sub_main {f g : ℍ → ℂ} {D K : ℝ} {m : ℕ} {z : ℍ} (hz : z ∈ cuspRegion)
    (hD : 0 ≤ D) (hf : ‖f z - g z‖ ≤ D) (hg : ‖g z‖ ≤ K / ‖nomeQ z‖ ^ m) :
    ‖f z‖ ≤ (D + K) * Real.exp (2 * π * m * z.im) := by
  have hq0 : 0 < ‖nomeQ z‖ := norm_pos_iff.mpr (nomeQ_ne_zero z)
  have hq1 : ‖nomeQ z‖ ≤ 1 := norm_nomeQ_le_one z hz
  have hinv : 1 / ‖nomeQ z‖ ^ m = Real.exp (2 * π * m * z.im) := by
    rw [one_div, ← inv_pow, inv_norm_nomeQ, ← Real.exp_nat_mul]; congr 1; ring
  have h1 : 1 ≤ 1 / ‖nomeQ z‖ ^ m := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hq0.le hq1
  calc ‖f z‖ = ‖(f z - g z) + g z‖ := by congr 1; ring
    _ ≤ ‖f z - g z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ D * (1 / ‖nomeQ z‖ ^ m) + K * (1 / ‖nomeQ z‖ ^ m) := by
        gcongr
        · exact hf.trans (le_mul_of_one_le_right hD h1)
        · rw [mul_one_div]; exact hg
    _ = (D + K) * Real.exp (2 * π * m * z.im) := by rw [← hinv]; ring

private lemma norm_main_one_le {q b c : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ ≤ 1) :
    ‖b / q + c‖ ≤ (‖b‖ + ‖c‖) / ‖q‖ := by
  have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have heq : b / q + c = (b + c * q) / q := by field_simp
  rw [heq, norm_div]
  gcongr
  calc ‖b + c * q‖ ≤ ‖b‖ + ‖c‖ * ‖q‖ := (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ ‖b‖ + ‖c‖ := by gcongr; exact mul_le_of_le_one_right (norm_nonneg _) hq1

private lemma norm_main_two_le {q a b c : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ ≤ 1) :
    ‖a / q ^ 2 + b / q + c‖ ≤ (‖a‖ + ‖b‖ + ‖c‖) / ‖q‖ ^ 2 := by
  have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have heq : a / q ^ 2 + b / q + c = (a + b * q + c * q ^ 2) / q ^ 2 := by field_simp
  rw [heq, norm_div, norm_pow]
  gcongr
  calc ‖a + b * q + c * q ^ 2‖ ≤ ‖a + b * q‖ + ‖c * q ^ 2‖ := norm_add_le _ _
    _ ≤ ‖a‖ + ‖b * q‖ + ‖c * q ^ 2‖ := by gcongr; exact norm_add_le _ _
    _ = ‖a‖ + ‖b‖ * ‖q‖ + ‖c‖ * ‖q‖ ^ 2 := by rw [norm_mul, norm_mul, norm_pow]
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
        gcongr
        · exact mul_le_of_le_one_right (norm_nonneg _) hq1
        · exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hn.le hq1)

private lemma neg_im_nonpos {c : ℝ} (hc : 0 ≤ c) {z : ℍ} (hz : z ∈ cuspRegion) :
    -c * z.im ≤ 0 := by
  have : (1 : ℝ) / 2 < z.im := hz
  nlinarith

/-- Growth of `φ₁` at the cusp: `‖φ₁(z)‖ ≤ C e^{2π Im z}` for `Im z > 1/2`. -/
private theorem norm_φ₂₄₁_le :
    ∃ C, ∀ z : ℍ, 1 / 2 < z.im → ‖φ₂₄₁ z‖ ≤ C * Real.exp (2 * π * z.im) := by
  obtain ⟨C, hC⟩ := norm_φ₂₄₁_sub_main_le
  refine ⟨|C| + 1 / π * (725760 + 113218560), fun z hz => ?_⟩
  have hq0 := nomeQ_ne_zero z
  have hq1 : ‖nomeQ z‖ ≤ 1 := norm_nomeQ_le_one z hz
  have h := norm_le_of_sub_main (f := φ₂₄₁) (g := fun z => I / π * (725760 / nomeQ z + 113218560))
    (m := 1) hz (abs_nonneg C)
    ((hC z hz).trans (mul_exp_le_abs (by nlinarith [Real.pi_pos, (hz : (1 : ℝ) / 2 < z.im)])))
    (K := 1 / π * (725760 + 113218560)) (by
      rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, pow_one, mul_div_assoc]
      gcongr
      refine (norm_main_one_le hq0 hq1).trans_eq ?_
      norm_num)
  simpa using h

/-- Growth of `φ₂` at the cusp: `‖φ₂(z)‖ ≤ C e^{4π Im z}` for `Im z > 1/2`. -/
private theorem norm_φ₂₄₂_le :
    ∃ C, ∀ z : ℍ, 1 / 2 < z.im → ‖φ₂₄₂ z‖ ≤ C * Real.exp (4 * π * z.im) := by
  obtain ⟨C, hC⟩ := norm_φ₂₄₂_sub_main_le
  refine ⟨|C| + (864 + 2218752 + 223140096) / π ^ 2, fun z hz => ?_⟩
  have hq0 := nomeQ_ne_zero z
  have hq1 : ‖nomeQ z‖ ≤ 1 := norm_nomeQ_le_one z hz
  have h := norm_le_of_sub_main (f := φ₂₄₂)
    (g := fun z => (864 / nomeQ z ^ 2 + 2218752 / nomeQ z + 223140096) / π ^ 2)
    (m := 2) hz (abs_nonneg C)
    ((hC z hz).trans (mul_exp_le_abs (by nlinarith [Real.pi_pos, (hz : (1 : ℝ) / 2 < z.im)])))
    (K := (864 + 2218752 + 223140096) / π ^ 2) (by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        div_right_comm _ (π ^ 2)]
      gcongr
      refine (norm_main_two_le hq0 hq1).trans_eq ?_
      norm_num)
  refine h.trans_eq ?_
  congr 2
  push_cast
  ring

/-! ### The kernels `ψ` -/

/-- Exponential decay of $\psi_S$ at the cusp [CKMRV, (3.2)]: for
$\psi_S = -(7 H_2^5 H_4^2 + 7 H_2^6 H_4 + 2 H_2^7)/\Delta^2$ (`ψS₂₄`), there is a real $C$ with
$\lvert \psi_S(z)\rvert \le C e^{-\pi \operatorname{Im} z}$ for every $z \in \mathbb{H}$ with
$\operatorname{Im} z > 1/2$. -/
public theorem norm_ψS₂₄_le :
    ∃ C, ∀ z : ℍ, 1 / 2 < z.im → ‖ψS₂₄ z‖ ≤ C * Real.exp (-π * z.im) := by
  obtain ⟨C, hC⟩ := exists_bound_div_Δ_sq approxOn_num_ψS₂₄
  refine ⟨C, fun z hz => ?_⟩
  have h := hC z hz
  rw [norm_nomeR_pow_div] at h
  unfold ψS₂₄
  rw [neg_div, norm_neg]
  exact h

/-- The `q^{1/2}`-expansion of `ψ_I` with remainder [CKMRV, (3.1)]: for `Im z > 1/2`,
`‖ψ_I(z) - (2 q⁻² - 464 q⁻¹ + 172128)‖ ≤ C e^{-π Im z}`, where `q = e^{2πiz}`. -/
private theorem norm_ψI₂₄_sub_main_le :
    ∃ C, ∀ z : ℍ, 1 / 2 < z.im →
      ‖ψI₂₄ z - (2 / nomeQ z ^ 2 - 464 / nomeQ z + 172128)‖ ≤ C * Real.exp (-π * z.im) := by
  obtain ⟨C, hC⟩ := exists_bound_div_Δ_sq_sub approxOn_num_ψI₂₄
  refine ⟨C, fun z hz => ?_⟩
  have hq : nomeQ z ≠ 0 := nomeQ_ne_zero z
  have h := hC z hz
  rw [norm_nomeR_pow_div] at h
  have heq : ψI₂₄ z - (2 / nomeQ z ^ 2 - 464 / nomeQ z + 172128) =
      (7 * H₄ z ^ 5 * H₂ z ^ 2 + 7 * H₄ z ^ 6 * H₂ z + 2 * H₄ z ^ 7) / Δ z ^ 2 -
        (2 - 464 * nomeQ z + 172128 * nomeQ z ^ 2) / nomeQ z ^ 2 := by
    unfold ψI₂₄; field_simp
  rw [heq]
  exact h

/-- Growth of `ψ_I` at the cusp: `‖ψ_I(z)‖ ≤ C e^{4π Im z}` for `Im z > 1/2`. -/
private theorem norm_ψI₂₄_le :
    ∃ C, ∀ z : ℍ, 1 / 2 < z.im → ‖ψI₂₄ z‖ ≤ C * Real.exp (4 * π * z.im) := by
  obtain ⟨C, hC⟩ := norm_ψI₂₄_sub_main_le
  refine ⟨|C| + (2 + 464 + 172128), fun z hz => ?_⟩
  have hq0 := nomeQ_ne_zero z
  have hq1 : ‖nomeQ z‖ ≤ 1 := norm_nomeQ_le_one z hz
  have h := norm_le_of_sub_main (f := ψI₂₄)
    (g := fun z => 2 / nomeQ z ^ 2 - 464 / nomeQ z + 172128) (m := 2) hz (abs_nonneg C)
    ((hC z hz).trans (mul_exp_le_abs (by nlinarith [Real.pi_pos, (hz : (1 : ℝ) / 2 < z.im)])))
    (K := 2 + 464 + 172128) (by
      have h2 := norm_main_two_le (a := 2) (b := -464) (c := 172128) hq0 hq1
      rw [neg_div, ← sub_eq_add_neg] at h2
      refine h2.trans_eq ?_
      norm_num)
  refine h.trans_eq ?_
  congr 2
  push_cast
  ring

/-- Growth of `ψ_T` at the cusp: `‖ψ_T(z)‖ ≤ C e^{4π Im z}` for `Im z > 1/2`. -/
private theorem norm_ψT₂₄_le :
    ∃ C, ∀ z : ℍ, 1 / 2 < z.im → ‖ψT₂₄ z‖ ≤ C * Real.exp (4 * π * z.im) := by
  obtain ⟨C₁, hC₁⟩ := norm_ψI₂₄_le
  obtain ⟨C₂, hC₂⟩ := norm_ψS₂₄_le
  refine ⟨|C₁| + |C₂|, fun z hz => ?_⟩
  have hT : ψT₂₄ z = ψI₂₄ z - ψS₂₄ z := by
    rw [ψI₂₄_eq_add, Pi.add_apply]; ring
  have hE : Real.exp (-π * z.im) ≤ Real.exp (4 * π * z.im) := by
    rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
  rw [hT]
  calc ‖ψI₂₄ z - ψS₂₄ z‖ ≤ ‖ψI₂₄ z‖ + ‖ψS₂₄ z‖ := norm_sub_le _ _
    _ ≤ |C₁| * Real.exp (4 * π * z.im) + |C₂| * Real.exp (4 * π * z.im) := by
        gcongr
        · exact (hC₁ z hz).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
        · exact (hC₂ z hz).trans
            (mul_le_mul (le_abs_self _) hE (Real.exp_pos _).le (abs_nonneg _))
    _ = (|C₁| + |C₂|) * Real.exp (4 * π * z.im) := by ring

/-! ### The imaginary axis -/

private lemma nomeQ_axisPt {t : ℝ} (ht : 0 < t) :
    nomeQ (axisPt t ht) = ((Real.exp (2 * π * t))⁻¹ : ℝ) := by
  rw [nomeQ, ← Real.exp_neg, Complex.ofReal_exp]
  congr 1
  change (2 * π * I * (I * t) : ℂ) = _
  push_cast
  linear_combination (2 * π * t : ℂ) * I_sq

private lemma exp_four_pi (t : ℝ) : Real.exp (4 * π * t) = Real.exp (2 * π * t) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma cuspRegion_axisPt {t : ℝ} (ht : 1 / 2 < t) :
    axisPt t (by linarith) ∈ cuspRegion := by
  change 1 / 2 < (axisPt t _).im
  rw [im_axisPt]; exact ht

/-- `φ(it) = O(e^{-2πt})` for `t > 1/2` [CKMRV, (2.1)]. -/
private theorem exists_bound_φ₂₄''_I_mul :
    ∃ C, ∀ t : ℝ, 1 / 2 < t → ‖φ₂₄'' (I * t)‖ ≤ C * Real.exp (-2 * π * t) := by
  obtain ⟨C, hC⟩ := norm_φ₂₄_le
  refine ⟨C, fun t ht => ?_⟩
  have h0 : 0 < t := by linarith
  have h := hC (axisPt t h0) (by rw [im_axisPt]; exact ht)
  rwa [im_axisPt, ← φ₂₄''_coe] at h

/-- `φ₁(it) = (i/π)(725760 e^{2πt} + 113218560) + O(e^{-2πt})` for `t > 1/2`
[CKMRV, (2.2)]. -/
private theorem exists_bound_φ₂₄₁''_I_mul_sub :
    ∃ C, ∀ t : ℝ, 1 / 2 < t →
      ‖φ₂₄₁'' (I * t) - I / π * (725760 * Real.exp (2 * π * t) + 113218560)‖ ≤
        C * Real.exp (-2 * π * t) := by
  obtain ⟨C, hC⟩ := norm_φ₂₄₁_sub_main_le
  refine ⟨C, fun t ht => ?_⟩
  have h0 : 0 < t := by linarith
  have h := hC (axisPt t h0) (by rw [im_axisPt]; exact ht)
  rw [im_axisPt] at h
  have hm : I / π * (725760 * Real.exp (2 * π * t) + 113218560) =
      I / π * (725760 / nomeQ (axisPt t h0) + 113218560) := by
    rw [nomeQ_axisPt, ofReal_inv, div_inv_eq_mul]
  rw [show φ₂₄₁'' (I * t) = φ₂₄₁ (axisPt t h0) from φ₂₄₁''_coe (axisPt t h0), hm]
  exact h

/-- `φ₂(it) = π⁻² (864 e^{4πt} + 2218752 e^{2πt} + 223140096) + O(e^{-2πt})` for `t > 1/2`
[CKMRV, (2.2)]. -/
private theorem exists_bound_φ₂₄₂''_I_mul_sub :
    ∃ C, ∀ t : ℝ, 1 / 2 < t →
      ‖φ₂₄₂'' (I * t) -
          (864 * Real.exp (4 * π * t) + 2218752 * Real.exp (2 * π * t) + 223140096) / π ^ 2‖ ≤
        C * Real.exp (-2 * π * t) := by
  obtain ⟨C, hC⟩ := norm_φ₂₄₂_sub_main_le
  refine ⟨C, fun t ht => ?_⟩
  have h0 : 0 < t := by linarith
  have h := hC (axisPt t h0) (by rw [im_axisPt]; exact ht)
  rw [im_axisPt] at h
  have hb : (Real.exp (2 * π * t) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hm : (864 * Real.exp (4 * π * t) + 2218752 * Real.exp (2 * π * t) + 223140096) /
      (π : ℂ) ^ 2 =
      (864 / nomeQ (axisPt t h0) ^ 2 + 2218752 / nomeQ (axisPt t h0) + 223140096) / π ^ 2 := by
    rw [nomeQ_axisPt, exp_four_pi]
    push_cast
    field_simp
  rw [show φ₂₄₂'' (I * t) = φ₂₄₂ (axisPt t h0) from φ₂₄₂''_coe (axisPt t h0), hm]
  exact h

/-- The main term $p$ of [CKMRV, (2.9)]: the real function
$p(t) = -\frac{864}{\pi^2} e^{4\pi t} + \frac{725760}{\pi}\, t\, e^{2\pi t} -
\frac{2218752}{\pi^2} e^{2\pi t} + \frac{113218560}{\pi}\, t - \frac{223140096}{\pi^2}$
of real $t$. -/
@[expose] public def p₂₄ (t : ℝ) : ℝ :=
  -(864 / π ^ 2) * Real.exp (4 * π * t) + 725760 / π * t * Real.exp (2 * π * t) -
    2218752 / π ^ 2 * Real.exp (2 * π * t) + 113218560 / π * t - 223140096 / π ^ 2

/-- [CKMRV, (2.9)]: $t^{10} \varphi(i/t) = p(t) + O(t^2 e^{-2\pi t})$; precisely, there is a real
$C$ with $\lvert t^{10} \varphi(i/t) - p(t)\rvert \le C t^2 e^{-2\pi t}$ for every real $t \ge 1$.
Here $p$ is `p₂₄` and $\varphi$ is the kernel
$\varphi = \big(25 E_4^4 - 49 E_6^2 E_4 + 48 E_6 E_4^2 E_2 + (-49 E_4^3 + 25 E_6^2) E_2^2\big)
/ \Delta^2$ (`φ₂₄`), evaluated through its extension `φ₂₄''` to $\mathbb{C}$ by $0$ off
$\mathbb{H}$ (note $i/t \in \mathbb{H}$). -/
public theorem exists_bound_t10_phi_sub_p :
    ∃ C, ∀ t : ℝ, 1 ≤ t →
      ‖(t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t‖ ≤ C * t ^ 2 * Real.exp (-2 * π * t) := by
  obtain ⟨C₀, hC₀⟩ := exists_bound_φ₂₄''_I_mul
  obtain ⟨C₁, hC₁⟩ := exists_bound_φ₂₄₁''_I_mul_sub
  obtain ⟨C₂, hC₂⟩ := exists_bound_φ₂₄₂''_I_mul_sub
  refine ⟨|C₀| + |C₁| + |C₂|, fun t ht => ?_⟩
  have h0 : 0 < t := by linarith
  have ht' : 1 / 2 < t := by linarith
  set e := Real.exp (-2 * π * t) with he
  have he0 : 0 < e := Real.exp_pos _
  set m₁ : ℂ := I / π * (725760 * Real.exp (2 * π * t) + 113218560) with hm₁
  set m₂ : ℂ := (864 * Real.exp (4 * π * t) + 2218752 * Real.exp (2 * π * t) + 223140096) /
    π ^ 2 with hm₂
  have hII : -(I * (t : ℂ)) * m₁ = t / π * (725760 * Real.exp (2 * π * t) + 113218560) := by
    rw [hm₁, show -(I * (t : ℂ)) * (I / π * (725760 * Real.exp (2 * π * t) + 113218560)) =
      -(I * I) * (t / π * (725760 * Real.exp (2 * π * t) + 113218560)) by ring, I_mul_I]
    ring
  have hmain : -(I * (t : ℂ)) * m₁ - m₂ = (p₂₄ t : ℂ) := by
    rw [hII, hm₂, p₂₄]
    push_cast
    ring
  have hsplit : (t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t =
      (t : ℂ) ^ 2 * φ₂₄'' (I * t) - I * t * (φ₂₄₁'' (I * t) - m₁) - (φ₂₄₂'' (I * t) - m₂) := by
    rw [φ₂₄''_I_div h0, ← hmain]
    ring
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have h1t2 : 1 ≤ t ^ 2 := by nlinarith
  rw [hsplit]
  calc ‖(t : ℂ) ^ 2 * φ₂₄'' (I * t) - I * t * (φ₂₄₁'' (I * t) - m₁) - (φ₂₄₂'' (I * t) - m₂)‖
      ≤ ‖(t : ℂ) ^ 2 * φ₂₄'' (I * t)‖ + ‖I * t * (φ₂₄₁'' (I * t) - m₁)‖ +
          ‖φ₂₄₂'' (I * t) - m₂‖ := norm_sub_le_of_le (norm_sub_le _ _) le_rfl
    _ = t ^ 2 * ‖φ₂₄'' (I * t)‖ + t * ‖φ₂₄₁'' (I * t) - m₁‖ + ‖φ₂₄₂'' (I * t) - m₂‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg h0.le, one_mul]
    _ ≤ t ^ 2 * (|C₀| * e) + t ^ 2 * (|C₁| * e) + t ^ 2 * (|C₂| * e) := by
        have hA : ‖φ₂₄'' (I * t)‖ ≤ |C₀| * e :=
          (hC₀ t ht').trans (mul_le_mul_of_nonneg_right (le_abs_self _) he0.le)
        have hB : ‖φ₂₄₁'' (I * t) - m₁‖ ≤ |C₁| * e :=
          (hC₁ t ht').trans (mul_le_mul_of_nonneg_right (le_abs_self _) he0.le)
        have hB₂ : ‖φ₂₄₂'' (I * t) - m₂‖ ≤ |C₂| * e :=
          (hC₂ t ht').trans (mul_le_mul_of_nonneg_right (le_abs_self _) he0.le)
        have hc₁ : 0 ≤ |C₁| * e := by positivity
        have hc₂ : 0 ≤ |C₂| * e := by positivity
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left hA (by positivity)
        · exact (mul_le_mul_of_nonneg_left hB h0.le).trans (mul_le_mul_of_nonneg_right ht2 hc₁)
        · exact hB₂.trans (le_mul_of_one_le_left hc₂ h1t2)
    _ = (|C₀| + |C₁| + |C₂|) * t ^ 2 * e := by ring

/-- [CKMRV, (2.3)]: $\varphi(i/t) = O(t^{-10} e^{4\pi t})$ as $t \to \infty$; precisely, there is a
real $C$ with $\lvert t^{10} \varphi(i/t)\rvert \le C e^{4\pi t}$ for every real $t \ge 1$, where
$\varphi$ is the kernel `φ₂₄`, evaluated through its extension `φ₂₄''` to $\mathbb{C}$ by $0$ off
$\mathbb{H}$. -/
public theorem exists_bound_t10_phi_I_div :
    ∃ C, ∀ t : ℝ, 1 ≤ t → ‖(t : ℂ) ^ 10 * φ₂₄'' (I / t)‖ ≤ C * Real.exp (4 * π * t) := by
  obtain ⟨C, hC⟩ := exists_bound_t10_phi_sub_p
  refine ⟨|C| + (864 / π ^ 2 + 725760 / π + 2218752 / π ^ 2 + 113218560 / π +
    223140096 / π ^ 2), fun t ht => ?_⟩
  have h0 : 0 < t := by linarith
  have hpi : 0 < π := Real.pi_pos
  have hpi1 : 1 ≤ π := by linarith [Real.two_le_pi]
  set E := Real.exp (2 * π * t) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have htE : t ≤ E := by
    have := Real.add_one_le_exp (2 * π * t)
    nlinarith
  have h4 : Real.exp (4 * π * t) = E ^ 2 := exp_four_pi t
  have hEe : Real.exp (-2 * π * t) = E⁻¹ := by rw [hE, ← Real.exp_neg]; congr 1; ring
  have hpE : |p₂₄ t| ≤ (864 / π ^ 2 + 725760 / π + 2218752 / π ^ 2 + 113218560 / π +
      223140096 / π ^ 2) * E ^ 2 := by
    rw [p₂₄, h4, abs_le]
    have hE2 : E ≤ E ^ 2 := by nlinarith
    have htE2 : t * E ≤ E ^ 2 := by nlinarith
    have ht2 : t ≤ E ^ 2 := by nlinarith
    have hc1 : 0 ≤ 864 / π ^ 2 := by positivity
    have hc2 : 0 ≤ 725760 / π := by positivity
    have hc3 : 0 ≤ 2218752 / π ^ 2 := by positivity
    have hc4 : 0 ≤ 113218560 / π := by positivity
    have hc5 : 0 ≤ 223140096 / π ^ 2 := by positivity
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left htE2 hc2,
      mul_le_mul_of_nonneg_left hE2 hc3, mul_le_mul_of_nonneg_left ht2 hc4,
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ E ^ 2 by nlinarith) hc5,
      mul_nonneg hc2 (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ E)), mul_nonneg hc4 h0.le,
      mul_nonneg hc3 (by linarith : (0 : ℝ) ≤ E)]
  have hrem : t ^ 2 * Real.exp (-2 * π * t) ≤ E ^ 2 := by
    rw [hEe]
    have hE0 : 0 < E := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hE0]
    nlinarith
  calc ‖(t : ℂ) ^ 10 * φ₂₄'' (I / t)‖
      = ‖((t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t) + (p₂₄ t : ℂ)‖ := by congr 1; ring
    _ ≤ ‖(t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t‖ + |p₂₄ t| := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |C| * E ^ 2 + (864 / π ^ 2 + 725760 / π + 2218752 / π ^ 2 + 113218560 / π +
          223140096 / π ^ 2) * E ^ 2 := by
        gcongr
        calc ‖(t : ℂ) ^ 10 * φ₂₄'' (I / t) - p₂₄ t‖ ≤ C * t ^ 2 * Real.exp (-2 * π * t) :=
              hC t ht
          _ ≤ |C| * (t ^ 2 * Real.exp (-2 * π * t)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |C| * E ^ 2 := by gcongr
    _ = _ := by rw [h4]; ring

/-- [CKMRV, (2.4)]: `φ(i/t) = O(e^{-2π/t})` as `t → 0`; precisely, there is `C` with
`‖φ(i/t)‖ ≤ C e^{-2π/t}` for all `0 < t < 2`. -/
private theorem exists_bound_phi_I_div_small :
    ∃ C, ∀ t : ℝ, 0 < t → t < 2 → ‖φ₂₄'' (I / t)‖ ≤ C * Real.exp (-2 * π / t) := by
  obtain ⟨C, hC⟩ := exists_bound_φ₂₄''_I_mul
  refine ⟨C, fun t ht ht2 => ?_⟩
  have h := hC (1 / t) (by rw [lt_div_iff₀ ht]; linarith)
  rw [Complex.ofReal_div, Complex.ofReal_one, mul_one_div] at h
  convert h using 3
  ring

/-- [CKMRV, (3.2)]: there is a real $C$ with $\lvert \psi_S(it)\rvert \le C e^{-\pi t}$ for every
real $t > 1/2$, where $\psi_S = -(7 H_2^5 H_4^2 + 7 H_2^6 H_4 + 2 H_2^7)/\Delta^2$ (`ψS₂₄`),
evaluated through its extension `ψS₂₄'` to $\mathbb{C}$ by $0$ off $\mathbb{H}$. -/
public theorem exists_bound_psiS_I_mul :
    ∃ C, ∀ t : ℝ, 1 / 2 < t → ‖ψS₂₄' (I * t)‖ ≤ C * Real.exp (-π * t) := by
  obtain ⟨C, hC⟩ := norm_ψS₂₄_le
  refine ⟨C, fun t ht => ?_⟩
  have h0 : 0 < t := by linarith
  have h := hC (axisPt t h0) (by rw [im_axisPt]; exact ht)
  rwa [im_axisPt, ← ψS₂₄'_coe] at h

/-- [CKMRV, p. 10]: $\psi_I(it) = 2 e^{4\pi t} - 464 e^{2\pi t} + 172128 + O(e^{-\pi t})$;
precisely, there is a real $C$ with
$\lvert \psi_I(it) - (2 e^{4\pi t} - 464 e^{2\pi t} + 172128)\rvert \le C e^{-\pi t}$ for every
real $t \ge 1$, where $\psi_I = (7 H_4^5 H_2^2 + 7 H_4^6 H_2 + 2 H_4^7)/\Delta^2$ (`ψI₂₄`),
evaluated through its extension `ψI₂₄'` to $\mathbb{C}$ by $0$ off $\mathbb{H}$. -/
public theorem exists_bound_psiI_sub_main :
    ∃ C, ∀ t : ℝ, 1 ≤ t →
      ‖ψI₂₄' (I * t) - (2 * Real.exp (4 * π * t) - 464 * Real.exp (2 * π * t) + 172128)‖ ≤
        C * Real.exp (-π * t) := by
  obtain ⟨C, hC⟩ := norm_ψI₂₄_sub_main_le
  refine ⟨C, fun t ht => ?_⟩
  have h0 : 0 < t := by linarith
  have h := hC (axisPt t h0) (by rw [im_axisPt]; linarith)
  rw [im_axisPt] at h
  have hb : (Real.exp (2 * π * t) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hm : (2 * Real.exp (4 * π * t) - 464 * Real.exp (2 * π * t) + 172128 : ℂ) =
      2 / nomeQ (axisPt t h0) ^ 2 - 464 / nomeQ (axisPt t h0) + 172128 := by
    rw [nomeQ_axisPt, exp_four_pi]
    push_cast
    field_simp
  rw [show ψI₂₄' (I * t) = ψI₂₄ (axisPt t h0) from ψI₂₄'_coe (axisPt t h0), hm]
  exact h

/-- [CKMRV, (3.3)]: $\psi_I(it) = O(e^{4\pi t})$ as $t \to \infty$; precisely, there is a real $C$
with $\lvert \psi_I(it)\rvert \le C e^{4\pi t}$ for every real $t > 1/2$, where
$\psi_I = (7 H_4^5 H_2^2 + 7 H_4^6 H_2 + 2 H_4^7)/\Delta^2$ (`ψI₂₄`), evaluated through its
extension `ψI₂₄'` to $\mathbb{C}$ by $0$ off $\mathbb{H}$. -/
public theorem exists_bound_psiI_I_mul :
    ∃ C, ∀ t : ℝ, 1 / 2 < t → ‖ψI₂₄' (I * t)‖ ≤ C * Real.exp (4 * π * t) := by
  obtain ⟨C, hC⟩ := norm_ψI₂₄_le
  refine ⟨C, fun t ht => ?_⟩
  have h0 : 0 < t := by linarith
  have h := hC (axisPt t h0) (by rw [im_axisPt]; exact ht)
  rwa [im_axisPt, ← ψI₂₄'_coe] at h

/-- [CKMRV, (3.4)]: $\psi_I(it) = O(t^{10} e^{-\pi/t})$ as $t \to 0$; precisely, there is a real
$C$ with $\lvert \psi_I(it)\rvert \le C t^{10} e^{-\pi/t}$ for every real $t$ with $0 < t < 2$,
where $\psi_I = (7 H_4^5 H_2^2 + 7 H_4^6 H_2 + 2 H_4^7)/\Delta^2$ (`ψI₂₄`), evaluated through its
extension `ψI₂₄'` to $\mathbb{C}$ by $0$ off $\mathbb{H}$. -/
public theorem exists_bound_psiI_I_mul_small :
    ∃ C, ∀ t : ℝ, 0 < t → t < 2 → ‖ψI₂₄' (I * t)‖ ≤ C * t ^ 10 * Real.exp (-π / t) := by
  obtain ⟨C, hC⟩ := exists_bound_psiS_I_mul
  refine ⟨C, fun t ht ht2 => ?_⟩
  have h := hC (1 / t) (by rw [lt_div_iff₀ ht]; linarith)
  rw [Complex.ofReal_div, Complex.ofReal_one, mul_one_div] at h
  rw [ψI₂₄'_I_mul ht, norm_mul, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  calc t ^ 10 * ‖ψS₂₄' (I / t)‖ ≤ t ^ 10 * (C * Real.exp (-π * (1 / t))) := by gcongr
    _ = C * t ^ 10 * Real.exp (-π / t) := by ring_nf

/-! ### The extensions to `ℂ` -/

private lemma extend_bound {F : ℍ → ℂ} {G : ℂ → ℂ}
    (hG : ∀ z : ℂ, (hz : 0 < z.im) → G z = F ⟨z, hz⟩) {C c : ℝ}
    (hF : ∀ z : ℍ, 1 / 2 < z.im → ‖F z‖ ≤ C * Real.exp (c * z.im)) :
    ∀ z : ℂ, 1 / 2 < z.im → ‖G z‖ ≤ C * Real.exp (c * z.im) := fun z hz => by
  have h0 : 0 < z.im := by linarith
  rw [hG z h0]
  exact hF ⟨z, h0⟩ hz

/-- Let `φ₂₄''` be the extension to $\mathbb{C}$, by $0$ off $\mathbb{H}$, of the kernel
$\varphi$ (`φ₂₄`) of [CKMRV, (2.1)]. There is a real $C$ with
$\lvert \varphi(z)\rvert \le C e^{-2\pi \operatorname{Im} z}$ for every $z \in \mathbb{C}$ with
$\operatorname{Im} z > 1/2$. -/
public theorem norm_φ₂₄''_le :
    ∃ C, ∀ z : ℂ, 1 / 2 < z.im → ‖φ₂₄'' z‖ ≤ C * Real.exp (-2 * π * z.im) := by
  obtain ⟨C, hC⟩ := norm_φ₂₄_le
  exact ⟨C, extend_bound (fun z hz => by simp [φ₂₄'', hz]) hC⟩

/-- Let `φ₂₄₁''` be the extension to $\mathbb{C}$, by $0$ off $\mathbb{H}$, of
$\varphi_1 = -\frac{6i}{\pi} \cdot \frac{48 E_6 E_4^2}{\Delta^2} -
\frac{12i}{\pi} \cdot \frac{E_2 (-49 E_4^3 + 25 E_6^2)}{\Delta^2}$ (`φ₂₄₁`). There is a real $C$
with $\lvert \varphi_1(z)\rvert \le C e^{2\pi \operatorname{Im} z}$ for every $z \in \mathbb{C}$
with $\operatorname{Im} z > 1/2$. -/
public theorem norm_φ₂₄₁''_le :
    ∃ C, ∀ z : ℂ, 1 / 2 < z.im → ‖φ₂₄₁'' z‖ ≤ C * Real.exp (2 * π * z.im) := by
  obtain ⟨C, hC⟩ := norm_φ₂₄₁_le
  exact ⟨C, extend_bound (fun z hz => by simp [φ₂₄₁'', hz]) hC⟩

/-- Let `φ₂₄₂''` be the extension to $\mathbb{C}$, by $0$ off $\mathbb{H}$, of
$\varphi_2 = -36 (-49 E_4^3 + 25 E_6^2)/(\pi^2 \Delta^2)$ (`φ₂₄₂`). There is a real $C$ with
$\lvert \varphi_2(z)\rvert \le C e^{4\pi \operatorname{Im} z}$ for every $z \in \mathbb{C}$ with
$\operatorname{Im} z > 1/2$. -/
public theorem norm_φ₂₄₂''_le :
    ∃ C, ∀ z : ℂ, 1 / 2 < z.im → ‖φ₂₄₂'' z‖ ≤ C * Real.exp (4 * π * z.im) := by
  obtain ⟨C, hC⟩ := norm_φ₂₄₂_le
  exact ⟨C, extend_bound (fun z hz => by simp [φ₂₄₂'', hz]) hC⟩

/-- `‖ψS₂₄'(z)‖ ≤ C e^{-π Im z}` for `z ∈ ℂ` with `Im z > 1/2` (see `norm_ψS₂₄_le`). -/
private theorem norm_ψS₂₄'_le :
    ∃ C, ∀ z : ℂ, 1 / 2 < z.im → ‖ψS₂₄' z‖ ≤ C * Real.exp (-π * z.im) := by
  obtain ⟨C, hC⟩ := norm_ψS₂₄_le
  exact ⟨C, extend_bound (fun z hz => by simp [ψS₂₄', hz]) hC⟩

/-- `‖ψI₂₄'(z)‖ ≤ C e^{4π Im z}` for `z ∈ ℂ` with `Im z > 1/2` (see `norm_ψI₂₄_le`). -/
private theorem norm_ψI₂₄'_le :
    ∃ C, ∀ z : ℂ, 1 / 2 < z.im → ‖ψI₂₄' z‖ ≤ C * Real.exp (4 * π * z.im) := by
  obtain ⟨C, hC⟩ := norm_ψI₂₄_le
  exact ⟨C, extend_bound (fun z hz => by simp [ψI₂₄', hz]) hC⟩

/-- Let `ψT₂₄'` be the extension to $\mathbb{C}$, by $0$ off $\mathbb{H}$, of
$\psi_T = (7 H_3^5 H_2^2 - 7 H_3^6 H_2 + 2 H_3^7)/\Delta^2$ (`ψT₂₄`). There is a real $C$ with
$\lvert \psi_T(z)\rvert \le C e^{4\pi \operatorname{Im} z}$ for every $z \in \mathbb{C}$ with
$\operatorname{Im} z > 1/2$. -/
public theorem norm_ψT₂₄'_le :
    ∃ C, ∀ z : ℂ, 1 / 2 < z.im → ‖ψT₂₄' z‖ ≤ C * Real.exp (4 * π * z.im) := by
  obtain ⟨C, hC⟩ := norm_ψT₂₄_le
  exact ⟨C, extend_bound (fun z hz => by simp [ψT₂₄', hz]) hC⟩

end

end MathlibExt.Geometry.SpherePacking.Dim24
