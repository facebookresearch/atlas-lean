/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Bounds for the derivatives of Dirichlet `L`-functions to the right of the line `Re s = 1`

For a Dirichlet character `χ` modulo `q ≥ 1`, `j ≥ 0` and `1 < Re s ≤ 2`, we bound the `j`-th
derivative of `L(s, χ)` by `C_j log(q(|Im s| + 3))^(j+1)`, after removing the polar part
`(φ(q)/q) (-1)^j j! / (s - 1)^(j+1)` when `χ` is principal.

The proof is by partial summation. On `Re s > 1` the derivative is the absolutely convergent
series `(-1)^j ∑ χ(n) (log n)^j n^(-s)`. Writing `∑_{n ≤ t} χ(n) = ρ t + E(t)` with
`ρ = φ(q)/q` for the principal character and `ρ = 0` otherwise, periodicity gives
`|E(t)| ≤ 3q`. We split the series at `N ≈ 9 q² (|Im s| + 3)²`: the head is bounded trivially by
the harmonic sum, and the tail is handled by Abel summation (`sum_mul_eq_sub_sub_integral_mul'`)
against `E`, with the main term `ρ ∫_1^∞ (log u)^j u^(-s) du = ρ j! / (s - 1)^(j+1)` computed
through an explicit antiderivative.

## Main results

* `exists_norm_iteratedDeriv_LFunction_le`: the derivative bounds described above.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics 74,
  Springer, 2000, Chapter 16.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open Filter Topology Finset


private lemma tendsto_log_pow_mul_rpow_neg (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun u : ℝ => Real.log u ^ k * u ^ (-δ)) atTop (𝓝 0) := by
  have := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ).tendsto_div_nhds_zero
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [Real.rpow_natCast, Real.rpow_neg hu.le, div_eq_mul_inv]

private lemma norm_log_pow_mul_cpow {u : ℝ} (hu : 1 ≤ u) (k : ℕ) (z : ℂ) :
    ‖(Real.log u : ℂ) ^ k * (u : ℂ) ^ z‖ = Real.log u ^ k * u ^ z.re := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hu),
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]

private lemma tendsto_log_pow_mul_cpow (k : ℕ) {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun u : ℝ => (Real.log u : ℂ) ^ k * (u : ℂ) ^ z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_log_pow_mul_rpow_neg k (neg_pos.mpr hz)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with u hu
  rw [norm_log_pow_mul_cpow hu, neg_neg]

-- An antiderivative of `(log u)^j u^(-s)`, defined by integrating by parts in `j`.
private noncomputable def antideriv (s : ℂ) : ℕ → ℝ → ℂ
  | 0, u => (u : ℂ) ^ (1 - s) / (1 - s)
  | j + 1, u =>
    ((Real.log u : ℂ) ^ (j + 1) * (u : ℂ) ^ (1 - s) - (j + 1) * antideriv s j u) / (1 - s)

private lemma hasDerivAt_ofReal_log {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((u : ℂ)⁻¹) u := by
  simpa using (Real.hasDerivAt_log hu.ne').ofReal_comp

private lemma hasDerivAt_antideriv {s : ℂ} (hs : s ≠ 1) (j : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (antideriv s j) ((Real.log u : ℂ) ^ j * (u : ℂ) ^ (-s)) u := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have hP := hasDerivAt_ofReal_cpow_const hu.ne' h1s
  have e : (1 - s - 1 : ℂ) = -s := by ring
  rw [e] at hP
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hpow : (u : ℂ) ^ (1 - s) = u * (u : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ hu', cpow_one]
  induction j with
  | zero =>
    convert hP.div_const (1 - s) using 1
    · funext x; rfl
    · field_simp
  | succ j ih =>
    have hL := (hasDerivAt_ofReal_log hu).pow (j + 1)
    have := ((hL.mul hP).sub (ih.const_mul ((j : ℂ) + 1))).div_const (1 - s)
    convert this using 1
    · funext x; rfl
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    rw [hpow]
    field_simp
    push_cast
    ring

private lemma antideriv_one {s : ℂ} (hs : s ≠ 1) (j : ℕ) :
    antideriv s j 1 = -(j.factorial : ℂ) / (s - 1) ^ (j + 1) := by
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have h' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  induction j with
  | zero =>
    simp only [antideriv, ofReal_one, one_cpow, Nat.factorial_zero, Nat.cast_one, zero_add,
      pow_one]
    field_simp
    ring
  | succ j ih =>
    simp only [antideriv, ih, Real.log_one, ofReal_zero, ofReal_one, one_cpow,
      Nat.factorial_succ, Nat.cast_mul]
    field_simp
    push_cast
    ring

private lemma tendsto_antideriv {s : ℂ} (hs : 1 < s.re) (j : ℕ) :
    Tendsto (antideriv s j) atTop (𝓝 0) := by
  have hz : (1 - s).re < 0 := by simp; linarith
  induction j with
  | zero =>
    have := (tendsto_log_pow_mul_cpow 0 hz).div_const (1 - s)
    simpa [antideriv] using this
  | succ j ih =>
    have := ((tendsto_log_pow_mul_cpow (j + 1) hz).sub (ih.const_mul ((j : ℂ) + 1))).div_const
      (1 - s)
    simpa [antideriv] using this

private lemma log_pow_le_rpow (j : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ^ j ≤ (2 * (j + 1 : ℝ)) ^ j * u ^ (1 / 2 : ℝ) := by
  set ε : ℝ := 1 / (2 * (j + 1))
  have hε : 0 < ε := by positivity
  have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ u) hε
  have h0 : 0 ≤ Real.log u := Real.log_nonneg hu
  have hεj : ε * j ≤ 1 / 2 := by
    simp only [ε]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  calc Real.log u ^ j ≤ (u ^ ε / ε) ^ j := pow_le_pow_left₀ h0 h j
    _ = (2 * (j + 1 : ℝ)) ^ j * u ^ (ε * j) := by
        rw [div_pow, ← Real.rpow_natCast (u ^ ε), ← Real.rpow_mul (by linarith)]
        simp only [ε]
        field_simp
        rw [← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow]
    _ ≤ _ := by gcongr


-- The summand `g(u) = (log u)^j u^(-s)`, as a function of a real variable.
private noncomputable def gf (s : ℂ) (j : ℕ) (u : ℝ) : ℂ := (Real.log u : ℂ) ^ j * (u : ℂ) ^ (-s)

-- The derivative `g'(u) = (j (log u)^(j-1) - s (log u)^j) u^(-s-1)`.
private noncomputable def gd (s : ℂ) (j : ℕ) (u : ℝ) : ℂ :=
  ((j : ℂ) * (Real.log u : ℂ) ^ (j - 1) - s * (Real.log u : ℂ) ^ j) * (u : ℂ) ^ (-s - 1)

private lemma hasDerivAt_gf {s : ℂ} (hs : s ≠ 0) (j : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (gf s j) (gd s j u) u := by
  have hP := hasDerivAt_ofReal_cpow_const hu.ne' (neg_ne_zero.mpr hs)
  have hL := (hasDerivAt_ofReal_log hu).pow j
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  convert hL.mul hP using 1
  · funext x; rfl
  simp only [gd, Pi.pow_apply]
  have : (u : ℂ) ^ (-s - 1) = (u : ℂ)⁻¹ * (u : ℂ) ^ (-s) := by
    rw [cpow_sub _ _ hu', cpow_one]; field_simp
  rw [this]
  ring

private lemma continuousOn_log_pow_mul_cpow {a b : ℝ} (ha : 0 < a) (k : ℕ) (z : ℂ) :
    ContinuousOn (fun u : ℝ => (Real.log u : ℂ) ^ k * (u : ℂ) ^ z) (Set.Icc a b) := by
  intro u hu
  have hu0 : u ≠ 0 := (ha.trans_le hu.1).ne'
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul
  · exact (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu0)).pow k
  · exact continuousAt_ofReal_cpow_const u z (Or.inr hu0)

private lemma continuousOn_gd {a b : ℝ} (ha : 0 < a) (s : ℂ) (j : ℕ) :
    ContinuousOn (gd s j) (Set.Icc a b) := by
  have h1 := continuousOn_log_pow_mul_cpow (b := b) ha (j - 1) (-s - 1)
  have h2 := continuousOn_log_pow_mul_cpow (b := b) ha j (-s - 1)
  have : gd s j = fun u => (j : ℂ) * ((Real.log u : ℂ) ^ (j - 1) * (u : ℂ) ^ (-s - 1)) -
      s * ((Real.log u : ℂ) ^ j * (u : ℂ) ^ (-s - 1)) := by
    funext u; simp only [gd]; ring
  rw [this]
  exact (h1.const_smul (j : ℂ)).sub (h2.const_smul s)

private lemma continuousOn_gf {a b : ℝ} (ha : 0 < a) (s : ℂ) (j : ℕ) :
    ContinuousOn (gf s j) (Set.Icc a b) :=
  continuousOn_log_pow_mul_cpow ha j (-s)

private lemma norm_gd_le {s : ℂ} (hs : 1 ≤ s.re) (j : ℕ) {u : ℝ} (hu : 3 ≤ u) :
    ‖gd s j u‖ ≤ (j + ‖s‖) * (2 * (j + 1 : ℝ)) ^ j * u ^ (-(3 / 2) : ℝ) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hlog1 : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    have := Real.exp_one_lt_d9
    linarith
  have hlog0 : 0 ≤ Real.log u := by linarith
  have hpow : Real.log u ^ (j - 1) ≤ Real.log u ^ j := pow_le_pow_right₀ hlog1 (Nat.sub_le j 1)
  have hcp : ‖(u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    apply Real.rpow_le_rpow_of_exponent_le hu1
    simp; linarith
  have hA := log_pow_le_rpow j hu1
  have hfac : ‖(j : ℂ) * (Real.log u : ℂ) ^ (j - 1) - s * (Real.log u : ℂ) ^ j‖ ≤
      (j + ‖s‖) * Real.log u ^ j := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hlog0, Complex.norm_natCast]
    nlinarith [norm_nonneg s, pow_nonneg hlog0 j, pow_nonneg hlog0 (j - 1),
      (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h32 : u ^ (-(3 / 2) : ℝ) = u ^ (1 / 2 : ℝ) * u ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hu0]; norm_num
  rw [gd, norm_mul, h32]
  have hjs : 0 ≤ (j : ℝ) + ‖s‖ := by positivity
  calc _ ≤ ((j + ‖s‖) * Real.log u ^ j) * u ^ (-2 : ℝ) :=
        mul_le_mul hfac hcp (norm_nonneg _) (by positivity)
    _ ≤ ((j + ‖s‖) * ((2 * (j + 1 : ℝ)) ^ j * u ^ (1 / 2 : ℝ))) * u ^ (-2 : ℝ) := by
        gcongr
    _ = _ := by ring

private lemma norm_gf_le {s : ℂ} (hs : 1 ≤ s.re) (j : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    ‖gf s j u‖ ≤ Real.log u ^ j * u⁻¹ := by
  rw [gf, norm_log_pow_mul_cpow hu, ← Real.rpow_neg_one]
  have : 0 ≤ Real.log u ^ j := pow_nonneg (Real.log_nonneg hu) j
  gcongr
  simp; linarith

private lemma gf_zero {s : ℂ} (hs : s ≠ 0) (j : ℕ) : gf s j 0 = 0 := by
  simp [gf, Complex.zero_cpow (neg_ne_zero.mpr hs)]


private lemma norm_head_le {s : ℂ} (hs : 1 ≤ s.re) (hs0 : s ≠ 0) (j : ℕ) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ k ∈ range (N + 1), gf s j k * c k‖ ≤ Real.log N ^ j * (1 + Real.log N) := by
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  calc _ ≤ ∑ k ∈ range (N + 1), Real.log N ^ j * (k : ℝ)⁻¹ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp [gf_zero hs0]
        · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
          calc ‖gf s j k‖ * ‖c k‖ ≤ ‖gf s j k‖ * 1 := by gcongr; exact hc k
            _ ≤ Real.log k ^ j * (k : ℝ)⁻¹ := by rw [mul_one]; exact norm_gf_le hs j hk1
            _ ≤ _ := by
              have := Real.log_nonneg hk1
              gcongr
    _ = Real.log N ^ j * harmonic N := by
        rw [← Finset.mul_sum, Finset.sum_range_succ']
        simp [harmonic]
    _ ≤ _ := by gcongr; exact harmonic_le_one_add_log N

private lemma norm_antideriv_sub_le {s : ℂ} (hs : 1 < s.re) (j : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ‖antideriv s j N - antideriv s j 1‖ ≤ Real.log N ^ j * Real.log N := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hFTC : ∫ u in (1 : ℝ)..N, gf s j u = antideriv s j N - antideriv s j 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u hu
      rw [Set.uIcc_of_le hN'] at hu
      exact hasDerivAt_antideriv hs1 j (by linarith [hu.1])
    · exact (continuousOn_gf one_pos s j).intervalIntegrable_of_Icc hN'
  rw [← hFTC]
  have hcont : ContinuousOn (fun u : ℝ => Real.log N ^ j * u⁻¹) (Set.Icc 1 N) :=
    continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hx.1])
  calc _ ≤ ∫ u in (1 : ℝ)..N, Real.log N ^ j * u⁻¹ := by
        apply intervalIntegral.norm_integral_le_of_norm_le hN'
        · refine Filter.Eventually.of_forall fun u hu => ?_
          refine (norm_gf_le hs.le j hu.1.le).trans ?_
          have h0 := Real.log_nonneg hu.1.le
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ h0 (Real.log_le_log (by linarith [hu.1]) hu.2) j)
            (inv_nonneg.mpr (by linarith [hu.1]))
        · exact hcont.intervalIntegrable_of_Icc hN'
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_inv, div_one]
        rw [Set.uIcc_of_le hN']
        intro h; linarith [h.1]

private lemma norm_integral_gd_mul_le {s : ℂ} (hs : 1 ≤ s.re) (j : ℕ) (F : ℝ → ℂ) (B : ℝ)
    (hF : ∀ t, 0 ≤ t → ‖F t‖ ≤ B) {N M : ℕ} (hN : 3 ≤ N) (hNM : N ≤ M) :
    ‖∫ t in Set.Ioc (N : ℝ) M, gd s j t * F t‖ ≤
      2 * (B * (j + ‖s‖) * (2 * (j + 1 : ℝ)) ^ j) * (N : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set C := B * (j + ‖s‖) * (2 * (j + 1 : ℝ)) ^ j
  have hB : 0 ≤ B := (norm_nonneg _).trans (hF 0 le_rfl)
  have h0 : (0 : ℝ) ∉ Set.uIcc (N : ℝ) M := by
    rw [Set.uIcc_of_le hNM']; intro h; linarith [h.1]
  rw [← intervalIntegral.integral_of_le hNM']
  calc _ ≤ ∫ t in (N : ℝ)..M, C * t ^ (-(3 / 2) : ℝ) := by
        apply intervalIntegral.norm_integral_le_of_norm_le hNM'
        · refine Filter.Eventually.of_forall fun t ht => ?_
          have ht3 : 3 ≤ t := by linarith [ht.1]
          rw [norm_mul]
          calc ‖gd s j t‖ * ‖F t‖ ≤
                ((j + ‖s‖) * (2 * (j + 1 : ℝ)) ^ j * t ^ (-(3 / 2) : ℝ)) * B :=
                mul_le_mul (norm_gd_le hs j ht3) (hF t (by linarith)) (norm_nonneg _)
                  (by positivity)
            _ = _ := by simp only [C]; ring
        · exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul C
    _ = C * (((M : ℝ) ^ (-(1 / 2) : ℝ) - (N : ℝ) ^ (-(1 / 2) : ℝ)) / (-(1 / 2))) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
        norm_num
    _ ≤ _ := by
        have hC : 0 ≤ C := by positivity
        have hM : 0 ≤ (M : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
        have : ((M : ℝ) ^ (-(1 / 2) : ℝ) - (N : ℝ) ^ (-(1 / 2) : ℝ)) / (-(1 / 2)) ≤
            2 * (N : ℝ) ^ (-(1 / 2) : ℝ) := by
          rw [div_neg, div_eq_mul_inv]; norm_num; linarith
        nlinarith


-- The error term `E(t) = ∑_{k ≤ t} c k - ρ t`.
private noncomputable def Ef (c : ℕ → ℂ) (ρ : ℝ) (t : ℝ) : ℂ :=
  (∑ k ∈ Icc 0 ⌊t⌋₊, c k) - (ρ : ℂ) * t

private lemma Ef_natCast (c : ℕ → ℂ) (ρ : ℝ) (M : ℕ) :
    Ef c ρ M = (∑ k ∈ Icc 0 M, c k) - (ρ : ℂ) * M := by
  simp [Ef]

-- The constant in the main estimate.
private noncomputable def Kc (j : ℕ) : ℝ := 4 + 2 * (j + 1) * (2 * (j + 1 : ℝ)) ^ j

private lemma sum_identity {s : ℂ} (hs1 : 1 < s.re) (j : ℕ) (c : ℕ → ℂ) (ρ : ℝ) {N M : ℕ}
    (hN : 3 ≤ N) (hNM : N ≤ M) :
    (∑ k ∈ range (M + 1), gf s j k * c k) - (ρ * (j.factorial : ℂ) / (s - 1) ^ (j + 1)) -
        (gf s j M * Ef c ρ M + ρ * antideriv s j M) =
      (∑ k ∈ range (N + 1), gf s j k * c k) - ρ * (antideriv s j N - antideriv s j 1) -
        gf s j N * Ef c ρ N - ∫ t in Set.Ioc (N : ℝ) M, gd s j t * Ef c ρ t := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs1; linarith
  have hs1' : s ≠ 1 := by rintro rfl; simp at hs1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hsplit : ∑ k ∈ range (M + 1), gf s j k * c k =
      (∑ k ∈ range (N + 1), gf s j k * c k) + ∑ k ∈ Ioc N M, gf s j k * c k := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le (N + 1)) (by omega : N + 1 ≤ M + 1),
      Ico_add_one_add_one_eq_Ioc]
  have hdiff : ∀ t ∈ Set.Icc (N : ℝ) M, DifferentiableAt ℝ (gf s j) t :=
    fun t ht => (hasDerivAt_gf hs0 j (by linarith [ht.1])).differentiableAt
  have hderiv_eq : Set.EqOn (deriv (gf s j)) (gd s j) (Set.Icc (N : ℝ) M) :=
    fun t ht => (hasDerivAt_gf hs0 j (by linarith [ht.1])).deriv
  have hgdint : MeasureTheory.IntegrableOn (gd s j) (Set.Icc (N : ℝ) M) :=
    (continuousOn_gd hN0 s j).integrableOn_Icc
  have hint : MeasureTheory.IntegrableOn (deriv (gf s j)) (Set.Icc (N : ℝ) M) :=
    hgdint.congr_fun hderiv_eq.symm measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul' c hNM hdiff hint
  have hcongr : ∫ t in Set.Ioc (N : ℝ) M, deriv (gf s j) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      ∫ t in Set.Ioc (N : ℝ) M, gd s j t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      (fun t ht => by simp only [hderiv_eq (Set.Ioc_subset_Icc_self ht)])
  have hS_int : MeasureTheory.IntegrableOn (fun t => gd s j t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
      (Set.Ioc (N : ℝ) M) :=
    (integrableOn_mul_sum_Icc c (Nat.cast_nonneg N) hgdint).mono_set Set.Ioc_subset_Icc_self
  have hT_int : MeasureTheory.IntegrableOn (fun t : ℝ => gd s j t * (t : ℂ))
      (Set.Ioc (N : ℝ) M) :=
    ((continuousOn_gd hN0 s j).mul
      Complex.continuous_ofReal.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsplitint : ∫ t in Set.Ioc (N : ℝ) M, gd s j t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      (∫ t in Set.Ioc (N : ℝ) M, gd s j t * Ef c ρ t) +
        ρ * ∫ t in Set.Ioc (N : ℝ) M, gd s j t * t := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add]
    · congr 1; funext t; simp only [Ef]; ring
    · refine (hS_int.sub (hT_int.const_mul (ρ : ℂ))).congr_fun (fun t _ => ?_) measurableSet_Ioc
      simp only [Pi.sub_apply, Ef]; ring
    · exact hT_int.const_mul _
  have hIBP : ∫ t in Set.Ioc (N : ℝ) M, gd s j t * t =
      (gf s j M * M - antideriv s j M) - (gf s j N * N - antideriv s j N) := by
    rw [← intervalIntegral.integral_of_le hNM']
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => gf s j u * u - antideriv s j u) ?_ ?_
    · intro u hu
      rw [Set.uIcc_of_le hNM'] at hu
      have hu0 : 0 < u := by linarith [hu.1]
      have h1 := (hasDerivAt_gf hs0 j hu0).mul (hasDerivAt_id u).ofReal_comp
      have h2 := hasDerivAt_antideriv hs1' j hu0
      convert h1.sub h2 using 1
      · funext x; simp [gf]
      · simp [gf]
    · exact ((continuousOn_gd hN0 s j).mul
        Complex.continuous_ofReal.continuousOn).intervalIntegrable_of_Icc hNM'
  rw [hsplit, habel, hcongr, hsplitint, hIBP, Ef_natCast, Ef_natCast, antideriv_one hs1']
  ring


private lemma core (j : ℕ) (c : ℕ → ℂ) (ρ B : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hB : 1 ≤ B)
    (hc : ∀ n, ‖c n‖ ≤ 1) (hE : ∀ t : ℝ, 0 ≤ t → ‖Ef c ρ t‖ ≤ B)
    {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re ≤ 2)
    (hsum : Summable fun n : ℕ => gf s j n * c n)
    (N : ℕ) (hN3 : 3 ≤ N) (hBN : B * (|s.im| + 3) ≤ Real.sqrt N) :
    ‖(∑' n : ℕ, gf s j n * c n) - ρ * (j.factorial : ℂ) / (s - 1) ^ (j + 1)‖ ≤
      Kc j * Real.log N ^ (j + 1) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs1; linarith
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hN0 : (0 : ℝ) < N := by linarith
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := by linarith
  set A : ℝ := (2 * (j + 1 : ℝ)) ^ j
  have hA : 0 ≤ A := by positivity
  have hLj : L ^ j ≤ L ^ (j + 1) := pow_le_pow_right₀ hL1 (Nat.le_succ j)
  have hL1' : 1 ≤ L ^ (j + 1) := one_le_pow₀ hL1
  -- bound on the rest
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hBN' : B ≤ N := by
    have h1 : B ≤ B * (|s.im| + 3) := by
      nlinarith [abs_nonneg s.im]
    have h2 : Real.sqrt N ≤ N := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hnorm_s : ‖s‖ ≤ 2 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos (by linarith : (0 : ℝ) < s.re)]; linarith
  have hbound : ∀ M : ℕ, N ≤ M →
      ‖(∑ k ∈ range (N + 1), gf s j k * c k) - ρ * (antideriv s j N - antideriv s j 1) -
        gf s j N * Ef c ρ N - ∫ t in Set.Ioc (N : ℝ) M, gd s j t * Ef c ρ t‖ ≤
        Kc j * L ^ (j + 1) := by
    intro M hNM
    have h1 := norm_head_le hs1.le hs0 j c hc (by omega : 1 ≤ N)
    have h2 := norm_antideriv_sub_le hs1 j (by omega : 1 ≤ N)
    have h3 : ‖gf s j N * Ef c ρ N‖ ≤ L ^ j := by
      rw [norm_mul]
      calc ‖gf s j N‖ * ‖Ef c ρ N‖ ≤ (L ^ j * (N : ℝ)⁻¹) * N :=
            mul_le_mul (norm_gf_le hs1.le j (by linarith)) ((hE N hN0.le).trans hBN')
              (norm_nonneg _) (by positivity)
        _ = L ^ j := by field_simp
    have h4 := norm_integral_gd_mul_le hs1.le j (Ef c ρ) B hE hN3 hNM
    have h4' : 2 * (B * (j + ‖s‖) * A) * (N : ℝ) ^ (-(1 / 2) : ℝ) ≤ 2 * (j + 1) * A := by
      rw [Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow]
      have : B * (j + ‖s‖) ≤ (j + 1) * Real.sqrt N := by
        have hjs : (j : ℝ) + ‖s‖ ≤ (j + 1) * (|s.im| + 3) := by
          nlinarith [abs_nonneg s.im, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        calc B * (j + ‖s‖) ≤ B * ((j + 1) * (|s.im| + 3)) := by gcongr
          _ = (j + 1) * (B * (|s.im| + 3)) := by ring
          _ ≤ _ := by gcongr
      rw [← div_eq_mul_inv, div_le_iff₀ hsqrt]
      nlinarith
    have hρn : ‖(ρ : ℂ) * (antideriv s j N - antideriv s j 1)‖ ≤ L ^ (j + 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, pow_succ]
      calc ρ * _ ≤ 1 * (L ^ j * L) := mul_le_mul hρ1 h2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have e1 := norm_sub_le ((∑ k ∈ range (N + 1), gf s j k * c k) -
      ρ * (antideriv s j N - antideriv s j 1) - gf s j N * Ef c ρ N)
      (∫ t in Set.Ioc (N : ℝ) M, gd s j t * Ef c ρ t)
    have e2 := norm_sub_le ((∑ k ∈ range (N + 1), gf s j k * c k) -
      ρ * (antideriv s j N - antideriv s j 1)) (gf s j N * Ef c ρ N)
    have e3 := norm_sub_le (∑ k ∈ range (N + 1), gf s j k * c k)
      ((ρ : ℂ) * (antideriv s j N - antideriv s j 1))
    have hK : Kc j * L ^ (j + 1) =
        2 * L ^ (j + 1) + L ^ (j + 1) + L ^ (j + 1) + 2 * (j + 1) * A * L ^ (j + 1) := by
      simp only [Kc, A]; ring
    rw [hK]
    have hA' : 2 * (j + 1) * A ≤ 2 * (j + 1) * A * L ^ (j + 1) := by
      have : 0 ≤ 2 * ((j : ℝ) + 1) * A := by positivity
      nlinarith
    have h1' : L ^ j * (1 + L) ≤ 2 * L ^ (j + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg hL0 j]
    linarith
  -- limit
  set Z : ℂ := ρ * (j.factorial : ℂ) / (s - 1) ^ (j + 1)
  have hpart : Tendsto (fun M : ℕ => ∑ k ∈ range (M + 1), gf s j k * c k) atTop
      (𝓝 (∑' n : ℕ, gf s j n * c n)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hg0 : Tendsto (fun M : ℕ => gf s j M) atTop (𝓝 0) :=
    (tendsto_log_pow_mul_cpow j (z := -s) (by simp; linarith)).comp
      tendsto_natCast_atTop_atTop
  have hgE : Tendsto (fun M : ℕ => gf s j M * Ef c ρ M) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun M : ℕ => ‖gf s j M‖ * B) (fun M => ?_) ?_
    · rw [norm_mul]; gcongr; exact hE M (Nat.cast_nonneg M)
    · simpa using hg0.norm.mul_const B
  have hG0 : Tendsto (fun M : ℕ => (ρ : ℂ) * antideriv s j M) atTop (𝓝 0) := by
    simpa using ((tendsto_antideriv hs1 j).comp tendsto_natCast_atTop_atTop).const_mul (ρ : ℂ)
  have hlim := (hpart.sub_const Z).sub (hgE.add hG0)
  rw [add_zero, sub_zero] at hlim
  refine le_of_tendsto hlim.norm (eventually_atTop.mpr ⟨N, fun M hM => ?_⟩)
  have := sum_identity hs1 j c ρ hN3 hM
  rw [this]
  exact hbound M hM


private lemma sum_range_zmod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ i ∈ range q, f i = ∑ x : ZMod q, f x := by
  refine Finset.sum_nbij' (fun i => (i : ZMod q)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro x _; simp [ZMod.val_lt]
  · intro i hi; simp only [Finset.mem_range] at hi; simp [Nat.mod_eq_of_lt hi]
  · intro x _; simp
  · intro i _; rfl

open scoped Classical in
-- The mean value `ρ` of `χ`: `φ(q)/q` if `χ` is principal, `0` otherwise.
private noncomputable def rhoChar {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ :=
  if χ = 1 then (q.totient : ℝ) / q else 0

private lemma rhoChar_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) : 0 ≤ rhoChar χ := by
  unfold rhoChar; split_ifs <;> positivity

private lemma rhoChar_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : rhoChar χ ≤ 1 := by
  unfold rhoChar
  split_ifs
  · have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    rw [div_le_one hq]; exact_mod_cast Nat.totient_le q
  · exact zero_le_one

private lemma sum_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ x : ZMod q, χ x = (rhoChar χ : ℂ) * q := by
  unfold rhoChar
  split_ifs with h
  · subst h
    have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    push_cast
    field_simp
  · simp [MulChar.sum_eq_zero_of_ne_one h]

private lemma sum_range_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ℕ) :
    ∑ k ∈ range (q * a), χ k = a * ∑ x : ZMod q, χ x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show q * (a + 1) = q * a + q by ring, Finset.sum_range_add, ih]
    have : ∀ x : ℕ, χ ((q * a + x : ℕ) : ZMod q) = χ x := fun x => by
      push_cast; simp
    simp only [this, sum_range_zmod (fun x => χ x)]
    push_cast; ring

private lemma norm_sum_range_char_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r : ℕ) :
    ‖∑ k ∈ range r, χ k‖ ≤ r := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ range r, ‖χ k‖ ≤ ∑ k ∈ range r, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => DirichletCharacter.norm_le_one χ _
    _ = r := by simp

private lemma norm_sum_range_sub_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖(∑ k ∈ range m, χ k) - (rhoChar χ : ℂ) * m‖ ≤ 2 * q := by
  obtain ⟨a, r, hr, rfl⟩ : ∃ a r, r < q ∧ m = q * a + r :=
    ⟨m / q, m % q, Nat.mod_lt _ (NeZero.pos q), (Nat.div_add_mod m q).symm⟩
  have : ∀ x : ℕ, χ ((q * a + x : ℕ) : ZMod q) = χ x := fun x => by
    push_cast; simp
  rw [Finset.sum_range_add, sum_range_mul, sum_char]
  simp only [this]
  have e : (a : ℂ) * ((rhoChar χ : ℂ) * q) + ∑ x ∈ range r, χ x -
      (rhoChar χ : ℂ) * ((q * a + r : ℕ) : ℂ) =
      (∑ x ∈ range r, χ x) - (rhoChar χ : ℂ) * r := by push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg (rhoChar_nonneg χ)]
  have h1 := norm_sum_range_char_le χ r
  have h2 : rhoChar χ * r ≤ r := by
    have := rhoChar_le_one χ
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have h3 : (r : ℝ) ≤ q := by exact_mod_cast hr.le
  linarith

private lemma norm_Ef_char_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : 0 ≤ t) :
    ‖Ef (fun n => χ n) (rhoChar χ) t‖ ≤ 3 * q := by
  set m := ⌊t⌋₊
  have h1 : (m : ℝ) ≤ t := Nat.floor_le ht
  have h2 : t < m + 1 := Nat.lt_floor_add_one t
  have e : Ef (fun n => χ n) (rhoChar χ) t =
      ((∑ k ∈ range (m + 1), χ k) - (rhoChar χ : ℂ) * ((m + 1 : ℕ) : ℂ)) +
        (rhoChar χ : ℂ) * ((m + 1 - t : ℝ) : ℂ) := by
    simp only [Ef, ← Nat.range_succ_eq_Icc_zero]
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h3 := norm_sum_range_sub_le χ (m + 1)
  have h4 : ‖(rhoChar χ : ℂ) * ((m + 1 - t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (rhoChar_nonneg χ),
      Real.norm_of_nonneg (by linarith)]
    have := rhoChar_le_one χ
    have := rhoChar_nonneg χ
    nlinarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  linarith


open LSeries in
private lemma iterate_logMul (f : ℕ → ℂ) (j n : ℕ) :
    (logMul^[j] f) n = Complex.log n ^ j * f n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', LSeries.logMul, ih]; ring

open LSeries in
private lemma term_logMul_eq {s : ℂ} (hs0 : s ≠ 0) (f : ℕ → ℂ) (j : ℕ) :
    term (logMul^[j] f) s = fun n : ℕ => gf s j n * f n := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [gf_zero hs0]
  · rw [LSeries.term_of_ne_zero hn, iterate_logMul, gf, Complex.ofReal_natCast,
      ← Complex.natCast_log, cpow_neg]
    ring

private lemma iteratedDeriv_LFunction_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (j : ℕ)
    {s : ℂ} (hs : 1 < s.re) :
    iteratedDeriv j (DirichletCharacter.LFunction χ) s =
      (-1) ^ j * ∑' n : ℕ, gf s j n * χ n ∧ Summable fun n : ℕ => gf s j n * χ n := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ => χ n) < s.re := by
    rw [DirichletCharacter.abscissaOfAbsConv_eq_one (NeZero.ne q) χ]
    exact_mod_cast hs
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s] LSeries (fun n : ℕ => χ n) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s ∈ {z : ℂ | 1 < z.re} from hs)] with z hz
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  have hsum : LSeriesSummable (LSeries.logMul^[j] fun n : ℕ => χ n) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rwa [LSeries.abscissaOfAbsConv_logPowMul])
  rw [LSeriesSummable, term_logMul_eq hs0] at hsum
  refine ⟨?_, hsum⟩
  rw [hev.iteratedDeriv_eq, LSeries_iteratedDeriv j habs, LSeries, term_logMul_eq hs0]

/-- **Derivatives of Dirichlet `L`-functions right of `Re s = 1`.** For every $j \ge 0$ there is
$C > 0$ such that for every $q \ge 1$ and every $s$ with $1 < \operatorname{Re} s \le 2$:
$|L^{(j)}(s, \chi)| \le C \log\bigl(q(|\operatorname{Im} s| + 3)\bigr)^{j+1}$ for every
non-principal Dirichlet character $\chi$ modulo $q$, and for the principal character $\chi_0$
modulo $q$,
$$\Bigl|L^{(j)}(s, \chi_0) - \frac{\varphi(q)}{q} \frac{(-1)^j j!}{(s-1)^{j+1}}\Bigr|
\le C \log\bigl(q(|\operatorname{Im} s| + 3)\bigr)^{j+1}.$$

Source: partial summation, as in H. Davenport, *Multiplicative Number Theory*, 3rd ed.,
Chapter 16. -/
theorem exists_norm_iteratedDeriv_LFunction_le (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (s : ℂ), 1 < s.re → s.re ≤ 2 →
      (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖iteratedDeriv j (LFunction χ) s‖ ≤ C * Real.log ((q : ℝ) * (|s.im| + 3)) ^ (j + 1)) ∧
      ‖iteratedDeriv j (LFunction (1 : DirichletCharacter ℂ q)) s -
          ((q.totient : ℂ) / q) * (-1) ^ j * (j.factorial : ℂ) / (s - 1) ^ (j + 1)‖ ≤
        C * Real.log ((q : ℝ) * (|s.im| + 3)) ^ (j + 1) := by
  have hK : 0 < Kc j := by unfold Kc; positivity
  refine ⟨Kc j * 6 ^ (j + 1), by positivity, ?_⟩
  intro q _ s hs1 hs2
  set Q : ℝ := (q : ℝ) * (|s.im| + 3) with hQ
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hQ3 : 3 ≤ Q := by nlinarith [abs_nonneg s.im]
  set N : ℕ := ⌈(3 * Q) ^ 2⌉₊ with hN
  have hNge : (3 * Q) ^ 2 ≤ N := Nat.le_ceil _
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hNle : (N : ℝ) ≤ Q ^ 6 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (3 * Q) ^ 2)
    rw [← hN] at this
    have hQ2 : 9 ≤ Q ^ 2 := by nlinarith
    have : Q ^ 6 = Q ^ 2 * (Q ^ 2) ^ 2 := by ring
    nlinarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : Real.log N ≤ 6 * Real.log Q := by
    calc Real.log N ≤ Real.log (Q ^ 6) := Real.log_le_log hN0 hNle
      _ = 6 * Real.log Q := by rw [Real.log_pow]; norm_num
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hBN : 3 * (q : ℝ) * (|s.im| + 3) ≤ Real.sqrt N := by
    rw [show 3 * (q : ℝ) * (|s.im| + 3) = Real.sqrt ((3 * Q) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]; ring]
    exact Real.sqrt_le_sqrt hNge
  have key : ∀ χ : DirichletCharacter ℂ q,
      ‖iteratedDeriv j (DirichletCharacter.LFunction χ) s -
          (rhoChar χ : ℂ) * (-1) ^ j * (j.factorial : ℂ) / (s - 1) ^ (j + 1)‖ ≤
        Kc j * 6 ^ (j + 1) * Real.log Q ^ (j + 1) := by
    intro χ
    obtain ⟨heq, hsum⟩ := iteratedDeriv_LFunction_eq χ j hs1
    have hcore := core j (fun n => χ n) (rhoChar χ) (3 * q) (rhoChar_nonneg χ)
      (rhoChar_le_one χ) (by linarith) (fun n => DirichletCharacter.norm_le_one χ _)
      (fun t ht => norm_Ef_char_le χ ht) hs1 hs2 hsum N hN3 hBN
    have e : iteratedDeriv j (DirichletCharacter.LFunction χ) s -
        (rhoChar χ : ℂ) * (-1) ^ j * (j.factorial : ℂ) / (s - 1) ^ (j + 1) =
        (-1) ^ j * ((∑' n : ℕ, gf s j n * χ n) -
          rhoChar χ * (j.factorial : ℂ) / (s - 1) ^ (j + 1)) := by
      rw [heq]; ring
    rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine hcore.trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
  refine ⟨fun χ hχ => ?_, ?_⟩
  · have := key χ
    simpa [rhoChar, hχ, mul_assoc] using this
  · have := key 1
    simpa [rhoChar, mul_assoc] using this


end MathlibExt.NumberTheory.SiegelWalfisz
