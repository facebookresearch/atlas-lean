/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Lattice sums of a parabolic cap, by Poisson summation

For `R ≥ 0` and `β ∈ ℝ`, `Σ_{m ∈ ℤ} (R - (m + β)²)_+ ≤ (4/3) R^{3/2} + √R/3 + ζ(3)/π³`.

## Proof

With `w = √R` and `φ(u) = (w² - u²)_+`, the Fourier transform `φ̂(ξ) = ∫ e^{-2πiuξ} φ(u) du` is the
difference `F(w) - F(-w)` of the antiderivative
`F(u) = e^{-iku} (i (w² - u²)/k - 2u/k² + 2i/k³)`, `k = 2πξ ≠ 0`, of its integrand, so
`|φ̂(ξ)| ≤ 4w/k² + 4/|k|³`, while `φ̂(0) = (4/3) w³`. Poisson summation
(`Real.tsum_eq_tsum_fourier_of_rpow_decay`) gives `Σ_m φ(m + β) = Σ_n φ̂(n) e^{2πinβ}`, whose real
part
is at most `φ̂(0) + Σ_{n ≠ 0} |φ̂(n)| ≤ (4/3) w³ + (2w/π²) ζ(2) + ζ(3)/π³`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Real Set Filter

namespace ParabolaCapPoisson

-- The parabolic cap `u ↦ (w² - u²)_+`, as a complex function.
private noncomputable def cap (w : ℝ) (u : ℝ) : ℂ := ((max (w ^ 2 - u ^ 2) 0 : ℝ) : ℂ)

private theorem continuous_cap (w : ℝ) : Continuous (cap w) := by
  unfold cap; fun_prop

private theorem cap_of_abs_le {w u : ℝ} (h : |u| ≤ w) : cap w u = ((w ^ 2 - u ^ 2 : ℝ) : ℂ) := by
  have : u ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) h 2
  simp [cap, max_eq_left (sub_nonneg.2 this)]

private theorem cap_of_le_abs {w u : ℝ} (hw : 0 ≤ w) (h : w ≤ |u|) : cap w u = 0 := by
  have : w ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ hw h 2
  simp [cap, max_eq_right (by linarith : w ^ 2 - u ^ 2 ≤ 0)]

-- The Fourier transform of the cap is an integral over `[-w, w]`.
private theorem fourier_cap_eq {w : ℝ} (hw : 0 ≤ w) (ξ : ℝ) :
    FourierTransform.fourier (cap w) ξ =
      ∫ v in -w..w, cexp (((-(2 * π * ξ * v)) : ℝ) * I) * ((w ^ 2 - v ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq, intervalIntegral.integral_of_le (by linarith),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-w) w)]
  · refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hv' : |v| ≤ w := abs_le.2 ⟨hv.1.le, hv.2⟩
    rw [Circle.smul_def, Real.fourierChar_apply, cap_of_abs_le hv', smul_eq_mul]
    congr 2
    push_cast; ring
  · intro v hv
    have : w ≤ |v| := by
      by_contra h
      push Not at h
      exact hv ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩
    rw [cap_of_le_abs hw this, smul_zero]

-- `e(v) = exp(-2πiξv)` and its derivative.
private theorem hasDerivAt_e (ξ v : ℝ) :
    HasDerivAt (fun v : ℝ => cexp (((-(2 * π * ξ * v)) : ℝ) * I))
      (cexp (((-(2 * π * ξ * v)) : ℝ) * I) * (((-(2 * π * ξ)) : ℝ) * I)) v := by
  have h1 : HasDerivAt (fun v : ℝ => -(2 * π * ξ * v)) (-(2 * π * ξ)) v := by
    have h := ((hasDerivAt_id' v).const_mul (2 * π * ξ)).neg
    simp only [mul_one] at h
    exact h
  exact (h1.ofReal_comp.mul_const I).cexp

-- The polynomial factor of the antiderivative, with `k = 2πξ`.
private noncomputable def poly (w : ℝ) (k : ℂ) (z : ℂ) : ℂ :=
  I * ((w : ℂ) ^ 2 - z ^ 2) / k - 2 * z / k ^ 2 + 2 * I / k ^ 3

private theorem hasDerivAt_poly (w : ℝ) (k : ℂ) (v : ℝ) :
    HasDerivAt (fun v : ℝ => poly w k v) (I * (-(2 * (v : ℂ))) / k - 2 / k ^ 2) v := by
  have h : HasDerivAt (poly w k) (I * (-(2 * (v : ℂ))) / k - 2 / k ^ 2) (v : ℂ) := by
    have h2 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * (v : ℂ)) (v : ℂ) := by
      simpa using hasDerivAt_pow 2 (v : ℂ)
    have hz := hasDerivAt_id' (v : ℂ)
    have h := ((((h2.const_sub ((w : ℂ) ^ 2)).const_mul I).div_const k).sub
      ((hz.const_mul 2).div_const (k ^ 2))).add_const (2 * I / k ^ 3)
    unfold poly
    convert h using 1
    ring
  exact h.comp_ofReal

-- The antiderivative of the integrand of `fourier_cap_eq`, for `ξ ≠ 0`.
private theorem hasDerivAt_anti (w : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (v : ℝ) :
    HasDerivAt
      (fun v : ℝ => cexp (((-(2 * π * ξ * v)) : ℝ) * I) * poly w ((2 * π * ξ : ℝ) : ℂ) v)
      (cexp (((-(2 * π * ξ * v)) : ℝ) * I) * ((w ^ 2 - v ^ 2 : ℝ) : ℂ)) v := by
  have hk : ((2 * π * ξ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ
  convert (hasDerivAt_e ξ v).mul (hasDerivAt_poly w ((2 * π * ξ : ℝ) : ℂ) v) using 1
  unfold poly
  field_simp
  push_cast
  ring_nf
  rw [I_sq]
  ring

private theorem norm_poly_le (w : ℝ) {k : ℝ} (hk : k ≠ 0) (s : ℝ) (hs : s = w ∨ s = -w) :
    ‖poly w k s‖ ≤ 2 * |w| / k ^ 2 + 2 / |k| ^ 3 := by
  have hs2 : (s : ℂ) ^ 2 = (w : ℂ) ^ 2 := by
    rcases hs with rfl | rfl <;> push_cast <;> ring
  have hsw : |s| = |w| := by rcases hs with rfl | rfl <;> simp
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  unfold poly
  rw [hs2, sub_self, mul_zero, zero_div, zero_sub]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_neg, norm_div, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_I,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hsw, sq_abs]
  norm_num

-- The Fourier transform of the cap away from `0`.
private theorem norm_fourier_cap_le {w : ℝ} (hw : 0 ≤ w) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖FourierTransform.fourier (cap w) ξ‖ ≤
      4 * w / (2 * π * ξ) ^ 2 + 4 / |2 * π * ξ| ^ 3 := by
  have hk : 2 * π * ξ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ
  rw [fourier_cap_eq hw, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_anti w hξ v) ((by fun_prop : Continuous fun v : ℝ =>
      cexp (((-(2 * π * ξ * v)) : ℝ) * I) * ((w ^ 2 - v ^ 2 : ℝ) : ℂ)).intervalIntegrable _ _)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul,
    one_mul]
  have h1 := norm_poly_le w hk w (Or.inl rfl)
  have h2 := norm_poly_le w hk (-w) (Or.inr rfl)
  rw [abs_of_nonneg hw] at h1 h2
  have h3 : 4 * w / (2 * π * ξ) ^ 2 + 4 / |2 * π * ξ| ^ 3 =
      2 * (2 * w / (2 * π * ξ) ^ 2 + 2 / |2 * π * ξ| ^ 3) := by ring
  linarith

-- The Fourier transform of the cap at `0` is its integral, `(4/3) w³`.
private theorem fourier_cap_zero {w : ℝ} (hw : 0 ≤ w) :
    FourierTransform.fourier (cap w) 0 = ((4 / 3 * w ^ 3 : ℝ) : ℂ) := by
  rw [fourier_cap_eq hw]
  simp only [mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun _ : ℝ => w ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun v : ℝ => v ^ 2).intervalIntegrable _ _), integral_pow,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

-- The bound on `‖φ̂(ξ)‖` used in the sum: `0` at `ξ = 0`, `4w/k² + 4/|k|³` (`k = 2πξ`) elsewhere.
private noncomputable def tailBound (w : ℝ) (ξ : ℝ) : ℝ :=
  if ξ = 0 then 0 else 4 * w / (2 * π * ξ) ^ 2 + 4 / |2 * π * ξ| ^ 3

private theorem tailBound_le (w : ℝ) {ξ : ℝ} (hξ : 1 ≤ |ξ|) :
    tailBound w ξ ≤ (w / π ^ 2 + 1 / (2 * π ^ 3)) * |ξ| ^ (-2 : ℝ) := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; norm_num at hξ
  have hpi := Real.pi_pos
  have ha : 0 < |ξ| := abs_pos.2 hξ0
  have e1 : (2 * π * ξ) ^ 2 = 4 * π ^ 2 * |ξ| ^ 2 := by rw [sq_abs]; ring
  have e2 : |2 * π * ξ| ^ 3 = 8 * π ^ 3 * |ξ| ^ 3 := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hpi]; ring
  simp only [tailBound, hξ0, ↓reduceIte]
  rw [e1, e2, Real.rpow_neg ha.le, Real.rpow_two]
  have h3 : |ξ| ^ 2 ≤ |ξ| ^ 3 := pow_le_pow_right₀ hξ (by norm_num)
  have k1 : 4 * w / (4 * π ^ 2 * |ξ| ^ 2) = w / π ^ 2 * (|ξ| ^ 2)⁻¹ := by field_simp
  have k2 : 4 / (8 * π ^ 3 * |ξ| ^ 3) ≤ 1 / (2 * π ^ 3) * (|ξ| ^ 2)⁻¹ := by
    rw [show 4 / (8 * π ^ 3 * |ξ| ^ 3) = 1 / (2 * π ^ 3) * (|ξ| ^ 3)⁻¹ by field_simp; ring]
    gcongr
  rw [add_mul]
  linarith

private theorem norm_fourier_cap_le_tailBound {w : ℝ} (hw : 0 ≤ w) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖FourierTransform.fourier (cap w) ξ‖ ≤ tailBound w ξ := by
  simp only [tailBound, hξ, ↓reduceIte]; exact norm_fourier_cap_le hw hξ

private theorem cap_isBigO {w : ℝ} (hw : 0 ≤ w) :
    cap w =O[cocompact ℝ] fun x => |x| ^ (-(2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop w] with x hx
  rw [cap_of_le_abs hw hx, norm_zero, zero_mul]

private theorem fourier_cap_isBigO {w : ℝ} (hw : 0 ≤ w) :
    FourierTransform.fourier (cap w) =O[cocompact ℝ] fun x => |x| ^ (-(2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (w / π ^ 2 + 1 / (2 * π ^ 3)) ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with x hx
  have hx' : 1 ≤ |x| := hx
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx'
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  exact (norm_fourier_cap_le_tailBound hw hx0).trans (tailBound_le w hx')

private theorem summable_tailBound {w : ℝ} (hw : 0 ≤ w) : Summable fun n : ℤ => tailBound w n := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ =>
    (w / π ^ 2 + 1 / (2 * π ^ 3)) * |(n : ℝ)| ^ (-(2 : ℝ)))
    ((Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).mul_left _) ?_
  filter_upwards [(Finset.range 1).image (fun n : ℕ => (n : ℤ)) |>.finite_toSet.compl_mem_cofinite]
    with n hn
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
  have h1 : 1 ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
  have h0 : 0 ≤ tailBound w n := by
    simp only [tailBound, Int.cast_eq_zero, hn0, ↓reduceIte]
    positivity
  rw [Real.norm_of_nonneg h0]
  exact tailBound_le w h1

-- `ζ(3) = Σ_{n ≥ 1} n^{-3}`, written over `ℕ`.
private noncomputable def zeta3 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3

private theorem tailBound_succ (w : ℝ) (k : ℕ) (s : ℝ) (hs : s = (k : ℝ) + 1 ∨ s = -((k : ℝ) + 1)) :
    tailBound w s =
      w / π ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) + 1 / (2 * π ^ 3) * (1 / ((k : ℝ) + 1) ^ 3) := by
  have hpi := Real.pi_pos
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> [exact hk.ne'; exact neg_ne_zero.2 hk.ne']
  have habs : |s| = (k : ℝ) + 1 := by
    rcases hs with rfl | rfl
    · exact abs_of_pos hk
    · rw [abs_neg, abs_of_pos hk]
  have e1 : (2 * π * s) ^ 2 = 4 * π ^ 2 * ((k : ℝ) + 1) ^ 2 := by
    rw [← sq_abs, abs_mul, abs_mul, abs_two, abs_of_pos hpi, habs]
    ring
  have e2 : |2 * π * s| ^ 3 = 8 * π ^ 3 * ((k : ℝ) + 1) ^ 3 := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hpi, habs]; ring
  simp only [tailBound, hs0, ↓reduceIte]
  rw [e1, e2]
  field_simp
  ring

private theorem hasSum_tailBound {w : ℝ} :
    HasSum (fun n : ℤ => tailBound w n) (w / 3 + zeta3 / π ^ 3) := by
  have hpi := Real.pi_pos
  have hs1 : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using this
  have hs2 : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3) zeta3 := by
    have h := (summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 (by norm_num : 1 < 3))
    exact (by simpa using h : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3).hasSum
  have hsucc : HasSum (fun k : ℕ => w / π ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) +
      1 / (2 * π ^ 3) * (1 / ((k : ℝ) + 1) ^ 3)) (w / 6 + zeta3 / (2 * π ^ 3)) := by
    convert (hs1.mul_left (w / π ^ 2)).add (hs2.mul_left (1 / (2 * π ^ 3))) using 1
    field_simp
  have hpos : HasSum (fun n : ℕ => tailBound w (n : ℤ)) (w / 6 + zeta3 / (2 * π ^ 3)) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Int.cast_zero, tailBound,
      ↓reduceIte, sub_zero]
    refine hsucc.congr_fun fun k => ?_
    have := tailBound_succ w k ((k : ℝ) + 1) (Or.inl rfl)
    simp only [tailBound] at this
    push_cast
    exact this
  have hneg : HasSum (fun n : ℕ => tailBound w (((-((n : ℤ) + 1)) : ℤ) : ℝ))
      (w / 6 + zeta3 / (2 * π ^ 3)) := by
    refine hsucc.congr_fun fun k => ?_
    have := tailBound_succ w k (-((k : ℝ) + 1)) (Or.inr rfl)
    push_cast
    exact this
  convert HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => tailBound w n) hpos hneg using 1
  ring

private theorem norm_fourier_cap_le_bound {w : ℝ} (hw : 0 ≤ w) (n : ℤ) :
    ‖FourierTransform.fourier (cap w) n‖ ≤
      tailBound w n + if n = 0 then 4 / 3 * w ^ 3 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, tailBound, ↓reduceIte, zero_add]
    rw [fourier_cap_zero hw, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · simp only [hn, ↓reduceIte, add_zero]
    exact norm_fourier_cap_le_tailBound hw (by exact_mod_cast hn)

end ParabolaCapPoisson

open ParabolaCapPoisson

/-- **Lattice sums of a parabolic cap.** For `R ≥ 0` and every real `β`,
$$\sum_{m \in \mathbb{Z}} \bigl(R - (m + \beta)^2\bigr)_+ \le \frac43 R^{3/2} + \frac{\sqrt R}{3}
  + \frac{\zeta(3)}{\pi^3},$$
where `x_+ = max x 0`, `R^{3/2}` is written `√R ^ 3` and `ζ(3)` is `∑' n : ℕ, 1 / (n + 1)^3`.

Source: recomputed (Poisson summation for `u ↦ (R - u²)_+`); it is the row bound in the proof of
Oesterlé's first example, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 1) (p. 316), whose proof
the exposé defers to the announced article [Oe]. -/
theorem tsum_max_sub_sq_le {R : ℝ} (hR : 0 ≤ R) (β : ℝ) :
    ∑' m : ℤ, max (R - ((m : ℝ) + β) ^ 2) 0 ≤
      4 / 3 * √R ^ 3 + √R / 3 + (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / π ^ 3 := by
  set w := √R with hw_def
  have hw : 0 ≤ w := Real.sqrt_nonneg R
  have hw2 : w ^ 2 = R := Real.sq_sqrt hR
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay (continuous_cap w) (by norm_num : (1 : ℝ) < 2)
    (cap_isBigO hw) (fourier_cap_isBigO hw) β
  set a : ℤ → ℂ := fun n => FourierTransform.fourier (cap w) n * fourier n (β : AddCircle (1 : ℝ))
    with ha
  set g : ℤ → ℝ := fun n => tailBound w n + if n = 0 then 4 / 3 * w ^ 3 else 0 with hg
  have hg_sum : HasSum g (w / 3 + zeta3 / π ^ 3 + 4 / 3 * w ^ 3) :=
    hasSum_tailBound.add (hasSum_ite_eq 0 (4 / 3 * w ^ 3))
  have hfour : ∀ n : ℤ, ‖fourier n (β : AddCircle (1 : ℝ))‖ ≤ 1 := fun n =>
    ((fourier n).norm_coe_le_norm _).trans (fourier_norm n).le
  have hag : ∀ n, ‖a n‖ ≤ g n := fun n => by
    rw [ha, norm_mul]
    calc _ ≤ ‖FourierTransform.fourier (cap w) n‖ * 1 :=
          mul_le_mul_of_nonneg_left (hfour n) (norm_nonneg _)
      _ ≤ g n := by rw [mul_one]; exact norm_fourier_cap_le_bound hw n
  have ha_sum : Summable a := Summable.of_norm_bounded hg_sum.summable hag
  have hLHS : ((∑' m : ℤ, max (R - ((m : ℝ) + β) ^ 2) 0 : ℝ) : ℂ) = ∑' n : ℤ, cap w (β + n) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    rw [cap, hw2, add_comm (m : ℝ) β]
  have hre : (∑' m : ℤ, max (R - ((m : ℝ) + β) ^ 2) 0) = (∑' n, a n).re := by
    rw [← hP, ← hLHS, Complex.ofReal_re]
  rw [hre, Complex.re_tsum ha_sum]
  calc ∑' n, (a n).re ≤ ∑' n, g n :=
        (Complex.reCLM.summable ha_sum).tsum_le_tsum
          (fun n => (Complex.re_le_norm _).trans (hag n)) hg_sum.summable
    _ = 4 / 3 * √R ^ 3 + √R / 3 + (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / π ^ 3 := by
        rw [hg_sum.tsum_eq, zeta3]; ring


end MetaMathlibExt
