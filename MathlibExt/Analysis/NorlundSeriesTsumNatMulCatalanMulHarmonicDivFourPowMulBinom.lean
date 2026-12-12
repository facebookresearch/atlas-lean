/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LSeries.RiemannZeta
import MathlibExt.Analysis.CatalanDigammaSeries
import MathlibExt.Analysis.OddWeightedCatalanSeries

/-!
# The index-weighted Catalan–harmonic series

Differentiation of the index-weighted Catalan series gives a digamma evaluation of the
Catalan–harmonic series with complex binomial denominators.

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 7, identity (15)
(`integers-2025-A18-thm-7`).
-/

open Filter Finset Topology

namespace MetaMathlibExt

private noncomputable def weightedTerm (n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) * catalan n / (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (z + j) / j)

private lemma weightedTerm_hasDerivAt (n : ℕ) (z : ℂ) (hz : 0 < z.re) :
    HasDerivAt
      (fun w : ℂ => (n : ℂ) * catalan n /
        (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (w + j) / j))
      (-(n : ℂ) * catalan n /
        (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (z + j) / j) *
          (Complex.digamma (n + z + 1) - Complex.digamma (z + 1))) z := by
  have hne (j : ℕ) : z + j ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hj (j : ℕ) (hj : j ∈ Icc 1 n) : (j : ℂ) ≠ 0 := by
    exact_mod_cast (show j ≠ 0 by have := (mem_Icc.mp hj).1; omega)
  have hf (j : ℕ) : HasDerivAt (fun w : ℂ => (w + j) / j) (1 / j) z :=
    (hasDerivAt_id z).add_const (j : ℂ) |>.div_const (j : ℂ)
  have hp := DifferentiableAt.fun_finsetProd (fun j (_ : j ∈ Icc 1 n) =>
    (hf j).differentiableAt)
  have hpn : (∏ j ∈ Icc 1 n, (z + j) / j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j h => div_ne_zero (hne j) (hj j h)
  have hl : deriv (fun w : ℂ => ∏ j ∈ Icc 1 n, (w + j) / j) z /
      (∏ j ∈ Icc 1 n, (z + j) / j) = ∑ j ∈ Icc 1 n, 1 / (z + j) := by
    change logDeriv (fun w : ℂ => ∏ j ∈ Icc 1 n, (w + j) / j) z = _
    rw [logDeriv_fun_prod (f := fun (j : ℕ) (w : ℂ) => (w + j) / j)
      (fun j h => div_ne_zero (hne j) (hj j h))
      (fun j _ => (hf j).differentiableAt)]
    apply sum_congr rfl
    intro j h
    rw [logDeriv_apply, (hf j).deriv]
    field_simp [hj j h]
  have hs (m : ℕ) : (∑ j ∈ Icc 1 m, 1 / (z + j)) =
      Complex.digamma (m + z + 1) - Complex.digamma (z + 1) := by
    have hpol (k : ℕ) : z + 1 ≠ -(k : ℂ) := by
      intro h
      have hr := congrArg Complex.re h
      simp at hr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [show (m : ℂ) + z + 1 = z + 1 + m by ring,
      Complex.digamma_apply_add_nat hpol m, add_sub_cancel_left]
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, one_div]
    apply sum_congr rfl
    intro j hj
    congr 1
    ring
  rw [hs n] at hl
  have hd := (hasDerivAt_const z ((n : ℂ) * catalan n)).div
    (hp.hasDerivAt.const_mul (4 ^ n : ℂ)) (mul_ne_zero (pow_ne_zero n (by norm_num)) hpn)
  apply hd.congr_deriv
  rw [← hl]
  field_simp [hpn]
  ring

private lemma weightedTerm_norm_le (n : ℕ) (w : ℂ) (a : ℝ) (ha : 0 < a)
    (hw : a ≤ w.re) :
    ‖weightedTerm n w‖ ≤
      ‖(2 * (n : ℂ) + 1) * catalan n /
        (4 ^ n * ∏ j ∈ Icc 1 n, ((a : ℂ) + j) / j)‖ := by
  have hp : 0 < ∏ j ∈ Icc 1 n, (a + (j : ℝ)) / j := by
    apply prod_pos
    intro j hj
    have hj' : 0 < j := (mem_Icc.mp hj).1
    positivity
  have he : ‖∏ j ∈ Icc 1 n, ((a : ℂ) + j) / j‖ =
      ∏ j ∈ Icc 1 n, (a + (j : ℝ)) / j := by
    rw [norm_prod]
    apply prod_congr rfl
    intro j hj
    rw [norm_div, show (a : ℂ) + j = ((a + (j : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_natCast]
  have hb : (∏ j ∈ Icc 1 n, (a + (j : ℝ)) / j) ≤
      ‖∏ j ∈ Icc 1 n, (w + j) / j‖ := by
    rw [norm_prod]
    apply prod_le_prod₀ (fun j hj => by positivity)
    intro j hj
    rw [norm_div, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg j)
    have h := Complex.re_le_norm (w + j)
    simp only [Complex.add_re, Complex.natCast_re] at h
    linarith
  simp only [weightedTerm, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  rw [show (2 * (n : ℂ) + 1) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), he]
  rw [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
  calc
    _ ≤ (n : ℝ) * (catalan n : ℝ) /
        (4 ^ n * ∏ j ∈ Icc 1 n, (a + (j : ℝ)) / j) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) hp)
        (mul_le_mul_of_nonneg_left hb (by positivity))
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (Nat.cast_nonneg (catalan n))) (mul_pos (by positivity) hp).le

private lemma weightedTerm_summable (z : ℂ) (hz : 1 / 2 < z.re) :
    Summable (fun n : ℕ => weightedTerm n z) := by
  exact (summable_odd_mul_catalan_div_four_pow_mul_binom (z := (z.re : ℂ))
    (by simpa using hz)).norm.of_norm_bounded
    (fun n => weightedTerm_norm_le n z z.re (by linarith) le_rfl)

private noncomputable def digammaGap (z : ℂ) : ℂ :=
  2 * Complex.digamma z - Complex.digamma (z + 1 / 2) - Complex.digamma (z - 1 / 2)

private noncomputable def reciprocalGap (j : ℕ) (z : ℂ) : ℂ :=
  1 / ((j : ℂ) + z + 1 / 2) + 1 / ((j : ℂ) + z - 1 / 2) - 2 / ((j : ℂ) + z)

private lemma reciprocalGap_hasSum (z : ℂ) (hz : 1 / 2 < z.re) :
    HasSum (fun j : ℕ => reciprocalGap j z) (digammaGap z) := by
  have hp (w : ℂ) (hw : 0 < w.re) (m : ℕ) : w ≠ -(m : ℂ) := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs := ((Complex.hasSum_digamma_series (z + 1) (by simp; linarith)).mul_left 2).sub
    (Complex.hasSum_digamma_series (z + 1 / 2 + 1) (by norm_num; linarith))
    |>.sub (Complex.hasSum_digamma_series (z - 1 / 2 + 1) (by norm_num; linarith))
  rw [Complex.digamma_apply_add_one _ (hp z (by linarith)),
    Complex.digamma_apply_add_one _ (hp (z + 1 / 2) (by norm_num; linarith)),
    Complex.digamma_apply_add_one _ (hp (z - 1 / 2) (by norm_num; linarith))] at hs
  rw [← hasSum_nat_add_iff' 1]
  convert hs.congr_fun (g := fun j : ℕ => reciprocalGap (j + 1) z)
    (fun j => by simp only [reciprocalGap, Complex.digammaSeriesTerm]; push_cast; ring) using 1
  simp only [digammaGap, reciprocalGap, sum_range_one, Nat.cast_zero, zero_add, one_div]
  ring

private lemma reciprocalGap_hasDerivAt (j : ℕ) (z : ℂ) (hz : 1 / 2 < z.re) :
    HasDerivAt (reciprocalGap j)
      (-(1 / ((j : ℂ) + z + 1 / 2) ^ 2 + 1 / ((j : ℂ) + z - 1 / 2) ^ 2 -
        2 / ((j : ℂ) + z) ^ 2)) z := by
  have hn : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hp : (j : ℂ) + z + 1 / 2 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith
  have hm : (j : ℂ) + z - 1 / 2 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith
  have h0 : (j : ℂ) + z ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith
  have hd := (((hasDerivAt_const z (1 : ℂ)).div
    (((hasDerivAt_id z).const_add (j : ℂ)).add_const (1 / 2)) hp).add
    ((hasDerivAt_const z (1 : ℂ)).div
      (((hasDerivAt_id z).const_add (j : ℂ)).sub_const (1 / 2)) hm)).sub
    ((hasDerivAt_const z (2 : ℂ)).div ((hasDerivAt_id z).const_add (j : ℂ)) h0)
  change HasDerivAt (reciprocalGap j) _ z at hd
  exact hd.congr_deriv (by simp only [id_eq]; ring)

private lemma reciprocalGap_norm_le (j : ℕ) (z : ℂ) (a : ℝ) (ha : 1 / 2 < a)
    (hz : a ≤ z.re) : ‖reciprocalGap j z‖ ≤ 1 / ((j : ℝ) + (a - 1 / 2)) ^ 2 := by
  let t : ℝ := (j : ℝ) + (a - 1 / 2)
  have ht : 0 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hb : t ≤ ‖(j : ℂ) + z - 1 / 2‖ := by
    have h := Complex.re_le_norm ((j : ℂ) + z - 1 / 2)
    norm_num at h
    dsimp [t]
    linarith
  have hc : t ≤ ‖(j : ℂ) + z‖ := by
    have h := Complex.re_le_norm ((j : ℂ) + z)
    norm_num at h
    dsimp [t]
    linarith
  have hd : t ≤ ‖(j : ℂ) + z + 1 / 2‖ := by
    have h := Complex.re_le_norm ((j : ℂ) + z + 1 / 2)
    norm_num at h
    dsimp [t]
    linarith
  have hn0 : (j : ℂ) + z ≠ 0 := norm_pos_iff.mp (ht.trans_le hc)
  have hn1 : (j : ℂ) + z - 1 / 2 ≠ 0 := norm_pos_iff.mp (ht.trans_le hb)
  have hn2 : (j : ℂ) + z + 1 / 2 ≠ 0 := norm_pos_iff.mp (ht.trans_le hd)
  have he : reciprocalGap j z =
      (1 / 2 : ℂ) / (((j : ℂ) + z - 1 / 2) * ((j : ℂ) + z)) -
        (1 / 2 : ℂ) / (((j : ℂ) + z + 1 / 2) * ((j : ℂ) + z)) := by
    unfold reciprocalGap
    generalize ((j : ℂ) + z) = u at hn0 hn1 hn2 ⊢
    calc
      _ = (1 / (u - 1 / 2) - 1 / u) - (1 / u - 1 / (u + 1 / 2)) := by ring
      _ = (1 * u - (u - 1 / 2) * 1) / ((u - 1 / 2) * u) -
          (1 * (u + 1 / 2) - u * 1) / (u * (u + 1 / 2)) := by
        rw [div_sub_div _ _ hn1 hn0, div_sub_div _ _ hn0 hn2]
      _ = _ := by congr 2 <;> ring
  rw [he]
  calc
    _ ≤ ‖(1 / 2 : ℂ) / (((j : ℂ) + z - 1 / 2) * ((j : ℂ) + z))‖ +
        ‖(1 / 2 : ℂ) / (((j : ℂ) + z + 1 / 2) * ((j : ℂ) + z))‖ := norm_sub_le _ _
    _ ≤ (1 / 2 : ℝ) / t ^ 2 + (1 / 2 : ℝ) / t ^ 2 := by
      simp only [norm_div, norm_mul]
      norm_num
      apply add_le_add
      · apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht)
        nlinarith [mul_le_mul hb hc ht.le (norm_nonneg _)]
      · apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht)
        nlinarith [mul_le_mul hd hc ht.le (norm_nonneg _)]
    _ = _ := by dsimp [t]; ring

private lemma reciprocalGap_hasDeriv_tsum (z : ℂ) (hz : 1 / 2 < z.re) :
    HasDerivAt digammaGap
      (-(∑' j : ℕ, (1 / ((j : ℂ) + z + 1 / 2) ^ 2 +
        1 / ((j : ℂ) + z - 1 / 2) ^ 2 - 2 / ((j : ℂ) + z) ^ 2))) z := by
  let a : ℝ := (z.re + 1 / 2) / 2
  let U : Set ℂ := {w : ℂ | a < w.re}
  have ha : 1 / 2 < a := by dsimp [a]; linarith
  have hzU : z ∈ U := by dsimp [U, a]; linarith
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsum : Summable (fun j : ℕ => 1 / ((j : ℝ) + (a - 1 / 2)) ^ 2) := by
    convert (Real.summable_one_div_nat_add_rpow (a - 1 / 2) 2).mpr (by norm_num) using 1
    ext j
    rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]), Real.rpow_two]
  have hf (j : ℕ) : DifferentiableOn ℂ (reciprocalGap j) U := by
    intro w hw
    exact (reciprocalGap_hasDerivAt j w (ha.trans hw)).differentiableAt.differentiableWithinAt
  have hbound (j : ℕ) (w : ℂ) (hw : w ∈ U) :
      ‖reciprocalGap j w‖ ≤ 1 / ((j : ℝ) + (a - 1 / 2)) ^ 2 :=
    reciprocalGap_norm_le j w a ha hw.le
  have hd := Complex.hasSum_deriv_of_summable_norm hsum hf hU hbound hzU
  have hdf := (Complex.differentiableOn_tsum_of_summable_norm hsum hf hU hbound).differentiableAt
    (hU.mem_nhds hzU)
  have he : (fun w : ℂ => ∑' j : ℕ, reciprocalGap j w) =ᶠ[𝓝 z] digammaGap := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    exact (reciprocalGap_hasSum w (ha.trans hw)).tsum_eq
  have hd' : HasSum (fun j : ℕ =>
      -(1 / ((j : ℂ) + z + 1 / 2) ^ 2 + 1 / ((j : ℂ) + z - 1 / 2) ^ 2 -
        2 / ((j : ℂ) + z) ^ 2)) (deriv digammaGap z) := by
    rw [he.deriv_eq] at hd
    simpa only [(reciprocalGap_hasDerivAt _ z hz).deriv] using hd
  have hv := hd'.tsum_eq
  rw [tsum_neg] at hv
  rw [hv]
  have h := hdf.hasDerivAt.congr_of_eventuallyEq he.symm
  rwa [he.deriv_eq] at h

private lemma weightedTerm_hasSum_deriv (z : ℂ) (hz : 1 / 2 < z.re) :
    HasSum (fun n : ℕ => -weightedTerm n z *
      (Complex.digamma (n + z + 1) - Complex.digamma (z + 1)))
      (digammaGap z - z * ∑' j : ℕ,
        (1 / ((j : ℂ) + z + 1 / 2) ^ 2 + 1 / ((j : ℂ) + z - 1 / 2) ^ 2 -
          2 / ((j : ℂ) + z) ^ 2)) := by
  let a : ℝ := (z.re + 1 / 2) / 2
  let U : Set ℂ := {w : ℂ | a < w.re}
  have ha : 1 / 2 < a := by dsimp [a]; linarith
  have hzU : z ∈ U := by dsimp [U, a]; linarith
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs := (summable_odd_mul_catalan_div_four_pow_mul_binom (z := (a : ℂ))
    (by simpa using ha)).norm
  have hf (n : ℕ) : DifferentiableOn ℂ (weightedTerm n) U := by
    intro w hw
    exact (weightedTerm_hasDerivAt n w (by dsimp [U] at hw; linarith)).differentiableAt
      |>.differentiableWithinAt
  have hb (n : ℕ) (w : ℂ) (hw : w ∈ U) :
      ‖weightedTerm n w‖ ≤ ‖(2 * (n : ℂ) + 1) * catalan n /
        (4 ^ n * ∏ j ∈ Icc 1 n, ((a : ℂ) + j) / j)‖ :=
    weightedTerm_norm_le n w a (by linarith) hw.le
  have hd := Complex.hasSum_deriv_of_summable_norm hs hf hU hb hzU
  have he : (fun w : ℂ => ∑' n : ℕ, weightedTerm n w) =ᶠ[𝓝 z]
      (fun w : ℂ => w * digammaGap w) := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    have h := tsum_nat_mul_catalan_div_four_pow_mul_binom (z := w) (ha.trans hw)
    change (∑' n : ℕ, weightedTerm n w) = _ at h
    rw [h]
    unfold digammaGap
    ring
  have ht (n : ℕ) : deriv (weightedTerm n) z = -weightedTerm n z *
      (Complex.digamma (n + z + 1) - Complex.digamma (z + 1)) := by
    change deriv (fun w : ℂ => (n : ℂ) * catalan n /
      (4 ^ n * ∏ j ∈ Icc 1 n, (w + j) / j)) z = _
    rw [(weightedTerm_hasDerivAt n z (by linarith)).deriv]
    unfold weightedTerm
    ring
  have hr := (hasDerivAt_id z).fun_mul (reciprocalGap_hasDeriv_tsum z hz)
  simp only [id_eq] at hr
  rw [he.deriv_eq, hr.deriv] at hd
  simp_rw [ht] at hd
  convert hd using 1
  ring

/-- **Digamma evaluation of the $n$-weighted Catalan–harmonic series with binomial
denominators.** Let $C_n$ be the $n$-th Catalan number, $\psi$ the digamma function and $\gamma$
the Euler–Mascheroni constant; for complex $w$ write $H_w = \psi(w + 1) + \gamma$, and for complex
$z$ write $\binom{n+z}{n} = \prod_{j=1}^{n} (z+j)/j$. For every complex number $z$ with
$\operatorname{Re} z > 1/2$,
$$\sum_{n=0}^{\infty} \frac{n\,C_n H_{n+z}}{4^n \binom{n+z}{n}} =
(z H_z - 1)\bigl(2\psi(z) - \psi(z + \tfrac12) - \psi(z - \tfrac12)\bigr) +
z \sum_{j=0}^{\infty} \Bigl(\frac{1}{(j + z + \frac12)^2} + \frac{1}{(j + z - \frac12)^2} -
\frac{2}{(j + z)^2}\Bigr).$$

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 7, identity (15)
(`integers-2025-A18-thm-7`). -/
public theorem tsum_nat_mul_catalan_mul_harmonic_div_four_pow_mul_binom {z : ℂ}
    (hz : 1 / 2 < z.re) :
    ∑' n : ℕ, (n : ℂ) * catalan n * (Complex.digamma (n + z + 1) + Real.eulerMascheroniConstant) /
        (4 ^ n * ∏ j ∈ Finset.Icc 1 n, (z + j) / j) =
      (z * (Complex.digamma (z + 1) + Real.eulerMascheroniConstant) - 1) *
          (2 * Complex.digamma z - Complex.digamma (z + 1 / 2) - Complex.digamma (z - 1 / 2)) +
        z * ∑' j : ℕ, (1 / ((j : ℂ) + z + 1 / 2) ^ 2 + 1 / ((j : ℂ) + z - 1 / 2) ^ 2 -
          2 / ((j : ℂ) + z) ^ 2)
    := by
  have hs := (weightedTerm_summable z hz).hasSum
  have hv : (∑' n : ℕ, weightedTerm n z) = z * digammaGap z := by
    have h := tsum_nat_mul_catalan_div_four_pow_mul_binom hz
    change (∑' n : ℕ, weightedTerm n z) = _ at h
    rw [h]
    unfold digammaGap
    ring
  rw [hv] at hs
  have h := (hs.mul_right (Complex.digamma (z + 1) + Real.eulerMascheroniConstant)).sub
    (weightedTerm_hasSum_deriv z hz)
  have h' := h.congr_fun (g := fun n : ℕ => (n : ℂ) * catalan n *
      (Complex.digamma (n + z + 1) + Real.eulerMascheroniConstant) /
        (4 ^ n * ∏ j ∈ Icc 1 n, (z + j) / j)) (fun n => by
      unfold weightedTerm
      ring)
  rw [h'.tsum_eq]
  unfold digammaGap
  ring

end MetaMathlibExt
