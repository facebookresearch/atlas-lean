/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.CatalanDigammaSeries
import MathlibExt.Analysis.HalfIntegerHarmonic

/-!
# Odd harmonic and Catalan–harmonic series

Differentiate the Catalan digamma series after dividing by its parameter.
Locally uniform convergence justifies the derivative, and half-integer harmonic
values evaluate the resulting reciprocal-square sums.

## References

Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18 (primary text: arXiv:2410.22343),
Theorem 4, identities (8) and (9).
-/

namespace MetaMathlibExt

open Filter Finset Topology

private noncomputable def term (n : ℕ) (z : ℂ) : ℂ :=
  (catalan n : ℂ) / 4 ^ n / z * ∏ j ∈ Icc 1 n, (j : ℂ) / (z + j)

private noncomputable def gap (n : ℕ) (z : ℂ) : ℂ :=
  1 / (z + n) - 1 / (z + n + 1 / 2)

private lemma term_eq (n : ℕ) (z : ℂ) :
    term n z = (catalan n : ℂ) /
      (4 ^ n * ∏ j ∈ Icc 1 n, (z + j) / j) / z := by
  simp only [term, div_eq_mul_inv, mul_inv_rev, prod_mul_distrib, prod_inv_distrib,
    inv_inv]
  ring

private lemma tsum_term {z : ℂ} (hz : 0 < z.re) :
    ∑' n : ℕ, term n z = 2 * (Complex.digamma (z + 1 / 2) - Complex.digamma z) := by
  simp_rw [term_eq]
  rw [tsum_div_const, tsum_catalan_div_four_pow_mul_binom hz]
  have hz0 : z ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    exact hz.ne'
  field_simp
  ring

private lemma term_hasDerivAt (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (term n) (-term n z *
      (1 / z + ∑ j ∈ Icc 1 n, 1 / (z + j))) z := by
  have hp : HasDerivAt (fun w : ℂ ↦ ∏ j ∈ Icc 1 n, (j : ℂ) / (w + j))
      (-(∏ j ∈ Icc 1 n, (j : ℂ) / (z + j)) *
        ∑ j ∈ Icc 1 n, 1 / (z + j)) z := by
    induction n with
    | zero => simpa using hasDerivAt_const z (1 : ℂ)
    | succ n ih =>
      have hd := (hasDerivAt_id z).add_const (n + 1 : ℂ)
      have hne : z + (n + 1 : ℂ) ≠ 0 := by
        apply ne_of_apply_ne Complex.re
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re]
        positivity
      have h := ih.mul ((hasDerivAt_const z (n + 1 : ℂ)).div hd hne)
      simp only [prod_Icc_succ_top (by omega : 1 ≤ n + 1),
        sum_Icc_succ_top (by omega : 1 ≤ n + 1)] at h ⊢
      convert h using 1
      · funext w
        simp only [Pi.mul_apply, Pi.div_apply, id_eq, Nat.cast_add, Nat.cast_one]
      · simp only [Pi.div_apply, id_eq, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, ← inv_pow]
        ring
  have hz0 : z ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    exact hz.ne'
  have h := ((hasDerivAt_const z ((catalan n : ℂ) / 4 ^ n)).div (hasDerivAt_id z) hz0).mul hp
  convert h using 1
  · rfl
  · simp only [term, Pi.div_apply, id_eq, div_eq_mul_inv, ← inv_pow]
    ring

private lemma term_differentiable (n : ℕ) :
    DifferentiableOn ℂ (term n) {z : ℂ | 1 / 4 < z.re} := by
  intro z hz
  exact (term_hasDerivAt n (by dsimp at hz; linarith)).differentiableAt.differentiableWithinAt

private lemma term_norm_le (n : ℕ) {z : ℂ} (hz : 1 / 4 < z.re) :
    ‖term n z‖ ≤ ‖term n (1 / 4)‖ := by
  have h (j : ℕ) : ‖(1 / 4 : ℂ) + j‖ ≤ ‖z + j‖ := by
    rw [show (1 / 4 : ℂ) + j = ((1 / 4 + (j : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := Complex.re_le_norm (z + j)
    simp only [Complex.add_re, Complex.natCast_re] at this
    linarith
  simp only [term, norm_mul, norm_div, norm_prod]
  apply mul_le_mul
  · apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    simpa using h 0
  · exact prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦
      div_le_div_of_nonneg_left (norm_nonneg _) (by
        rw [show (1 / 4 : ℂ) + j = ((1 / 4 + (j : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        positivity) (h j)
  · positivity
  · positivity

private lemma summable_term_quarter : Summable (fun n ↦ ‖term n (1 / 4)‖) := by
  have hcot : Complex.cot ((Real.pi : ℂ) * (1 / 4)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cot, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four, div_self (by positivity), Complex.ofReal_one]
  have hψ := Complex.digamma_one_sub (s := 1 / 4) (by
    intro m hm
    have h := congrArg Complex.re hm
    norm_num at h
    have h0 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
    have h1 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
    omega)
  rw [hcot, mul_one] at hψ
  have ht := tsum_term (z := 1 / 4) (by norm_num)
  have hne : (∑' n : ℕ, term n (1 / 4)) ≠ 0 := by
    rw [ht]
    have h : Complex.digamma (1 / 4 + 1 / 2) - Complex.digamma (1 / 4) = Real.pi := by
      norm_num at hψ ⊢
      linear_combination hψ
    rw [h]
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hs : Summable (fun n ↦ term n (1 / 4)) := by
    by_contra h
    exact hne (tsum_eq_zero_of_not_summable h)
  exact hs.norm

private lemma gap_hasDerivAt (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (gap n) (-1 / (z + n) ^ 2 + 1 / (z + n + 1 / 2) ^ 2) z := by
  have h₁ : z + n ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re]
    positivity
  have h₂ : z + n + 1 / 2 ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    norm_num
    positivity
  have h := ((hasDerivAt_const z (1 : ℂ)).div ((hasDerivAt_id z).add_const (n : ℂ)) h₁).sub
    ((hasDerivAt_const z (1 : ℂ)).div (((hasDerivAt_id z).add_const (n : ℂ)).add_const (1 / 2)) h₂)
  convert h using 1
  · rfl
  · simp only [id_eq]
    ring

private lemma gap_differentiable (n : ℕ) :
    DifferentiableOn ℂ (gap n) {z : ℂ | 1 / 4 < z.re} := by
  intro z hz
  have hpos : 0 < z.re := by change 1 / 4 < z.re at hz; linarith
  exact (gap_hasDerivAt n hpos).differentiableAt.differentiableWithinAt

private lemma gap_norm_le (n : ℕ) {z : ℂ} (hz : 1 / 4 < z.re) :
    ‖gap n z‖ ≤ 8 / ((n : ℝ) + 1) ^ 2 := by
  have ha : ((n : ℝ) + 1) / 4 ≤ ‖z + n‖ := by
    have := Complex.re_le_norm (z + n)
    simp only [Complex.add_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : ((n : ℝ) + 1) / 4 ≤ ‖z + n + 1 / 2‖ := by
    have := Complex.re_le_norm (z + n + 1 / 2)
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ : z + n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) ha)
  have h₂ : z + n + 1 / 2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hb)
  have he : gap n z = (1 / 2) / ((z + n) * (z + n + 1 / 2)) := by
    dsimp [gap]
    rw [div_sub_div _ _ h₁ h₂]
    congr 1
    ring
  rw [he, norm_div, norm_mul]
  norm_num
  calc
    _ ≤ (1 / 2) / ((((n : ℝ) + 1) / 4) * (((n : ℝ) + 1) / 4)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul ha hb (by positivity) (norm_nonneg _))
    _ = _ := by field_simp; ring

private lemma tsum_term_eq_gap {z : ℂ} (hz : 0 < z.re) :
    ∑' n : ℕ, term n z = 2 * ∑' n : ℕ, gap n z := by
  have hp (w : ℂ) (hw : 0 < w.re) (m : ℕ) : w ≠ -(m : ℂ) := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hz' : 0 < (z + 1 / 2).re := by norm_num; linarith
  have h := (Complex.hasSum_digamma_series (z + 1 / 2 + 1) (by simp; linarith)).sub
    (Complex.hasSum_digamma_series (z + 1) (by simp; linarith))
  have hc : HasSum (fun n : ℕ ↦ gap (n + 1) z)
      (Complex.digamma (z + 1 / 2 + 1) + Real.eulerMascheroniConstant -
        (Complex.digamma (z + 1) + Real.eulerMascheroniConstant)) :=
    h.congr_fun (fun n ↦ by dsimp [Complex.digammaSeriesTerm, gap]; push_cast; ring)
  have hs : HasSum (fun n : ℕ ↦ gap (n + 1) z)
      (Complex.digamma (z + 1 / 2 + 1) - Complex.digamma (z + 1)) := by
    convert hc using 1
    ring
  have ht : HasSum (fun n : ℕ ↦ gap n z)
      (Complex.digamma (z + 1 / 2 + 1) - Complex.digamma (z + 1) + gap 0 z) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using hs
  rw [Complex.digamma_apply_add_one _ (hp _ hz'),
    Complex.digamma_apply_add_one _ (hp _ hz)] at ht
  rw [tsum_term hz, ht.tsum_eq]
  simp only [gap, Nat.cast_zero, add_zero, one_div]
  ring

private lemma derivative_series {z : ℂ} (hz : 1 / 4 < z.re) :
    ∑' n : ℕ, -term n z * (1 / z + ∑ j ∈ Icc 1 n, 1 / (z + j)) =
      2 * ∑' n : ℕ, (-1 / (z + n) ^ 2 + 1 / (z + n + 1 / 2) ^ 2) := by
  have hopen : IsOpen {w : ℂ | 1 / 4 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hq := Complex.hasSum_deriv_of_summable_norm summable_term_quarter
    term_differentiable hopen (fun n w hw ↦ term_norm_le n hw) hz
  have hbasel : Summable (fun n : ℕ ↦ 8 / ((n : ℝ) + 1) ^ 2) := by
    have hs := ((hasSum_nat_add_iff' 1).2 hasSum_zeta_two).summable
    simpa only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one, one_mul] using hs.mul_left 8
  have hg := Complex.hasSum_deriv_of_summable_norm hbasel
    gap_differentiable
    hopen (fun n w hw ↦ gap_norm_le n hw) hz
  have he : (fun w : ℂ ↦ ∑' n, term n w) =ᶠ[𝓝 z]
      (fun w : ℂ ↦ 2 * ∑' n, gap n w) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact tsum_term_eq_gap (by change 1 / 4 < w.re at hw; linarith)
  have hd := (Complex.differentiableOn_tsum_of_summable_norm hbasel
    gap_differentiable
    hopen (fun n w hw ↦ gap_norm_le n hw)).differentiableAt (hopen.mem_nhds hz)
  rw [he.deriv_eq, (hd.hasDerivAt.const_mul 2).deriv] at hq
  rw [← hg.tsum_eq] at hq
  simpa only [(term_hasDerivAt _ (by linarith : 0 < z.re)).deriv,
    (gap_hasDerivAt _ (by linarith : 0 < z.re)).deriv] using hq.tsum_eq

private lemma term_half (n : ℕ) :
    term n (1 / 2) = 2 / (((n : ℂ) + 1) * (2 * n + 1)) := by
  have hp : (∏ j ∈ Icc 1 n, (j : ℂ) / (1 / 2 + j)) *
      (n.centralBinom : ℂ) * (2 * n + 1) = 4 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hr : (n + 1 : ℂ) * (n + 1).centralBinom =
          2 * (2 * n + 1) * n.centralBinom := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      rw [prod_Icc_succ_top (by omega : 1 ≤ n + 1), pow_succ, Nat.cast_succ,
        (eq_div_iff hn).mpr ((mul_comm _ _).trans hr)]
      rw [show (1 / 2 : ℂ) + (n + 1) = (2 * n + 3) / 2 by ring]
      have hn' : (2 * n + 3 : ℂ) ≠ 0 := by
        apply ne_of_apply_ne Complex.re
        norm_num
        positivity
      generalize (∏ j ∈ Icc 1 n, (j : ℂ) / (1 / 2 + j)) = P at ih ⊢
      calc
        _ = 4 * (P * n.centralBinom * (2 * n + 1)) := by
          have hn'' : ((n : ℂ) * 2 + 3) ≠ 0 := by simpa [mul_comm] using hn'
          field_simp [hn, hn', hn'']
          ring
        _ = _ := by rw [ih]; ring
  have hc : (n.centralBinom : ℂ) = ((n : ℂ) + 1) * catalan n := by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom n).symm
  rw [hc] at hp
  dsimp [term]
  generalize (∏ j ∈ Icc 1 n, (j : ℂ) / (1 / 2 + j)) = P at hp ⊢
  have hden : (((n : ℂ) + 1) * (2 * n + 1)) ≠ 0 := by
    apply mul_ne_zero <;> apply ne_of_apply_ne Complex.re <;> norm_num <;> positivity
  have he : P * (catalan n : ℂ) = 4 ^ n / (((n : ℂ) + 1) * (2 * n + 1)) := by
    apply (eq_div_iff hden).mpr
    linear_combination hp
  calc
    _ = 2 * (P * (catalan n : ℂ)) / 4 ^ n := by ring
    _ = _ := by rw [he]; field_simp

private lemma term_one (n : ℕ) :
    term n 1 = (catalan n : ℂ) / 4 ^ n / ((n : ℂ) + 1) := by
  have hp : (∏ j ∈ Icc 1 n, (j : ℂ) / (1 + j)) = 1 / ((n : ℂ) + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.cast_succ]
      field_simp
      ring
  rw [term, hp]
  simp only [div_one, mul_one_div]

private lemma weight_half (n : ℕ) :
    1 / (1 / 2 : ℂ) + ∑ j ∈ Icc 1 n, 1 / ((1 / 2 : ℂ) + j) =
      2 * ∑ j ∈ range (n + 1), 1 / (2 * (j : ℂ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← add_assoc, ih, sum_range_succ _ (n + 1)]
    rw [show (1 / 2 : ℂ) + (n + 1 : ℕ) = (2 * (n + 1 : ℕ) + 1) / 2 by ring]
    simp only [one_div, inv_div]
    ring

private lemma weight_one (n : ℕ) :
    1 / (1 : ℂ) + ∑ j ∈ Icc 1 n, 1 / (1 + (j : ℂ)) = (harmonic (n + 1) : ℂ) := by
  induction n with
  | zero => norm_num [harmonic]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← add_assoc, ih, harmonic_succ (n + 1)]
    push_cast
    ring

@[expose] public section

/-- **An odd harmonic series for $\pi^2/6$ and a Catalan–harmonic series for $8 - 2\pi^2/3$.**
Let $O_k = \sum_{j=1}^{k} 1/(2j-1)$ be the $k$-th odd harmonic number, $C_n$ the $n$-th Catalan
number and $H_k = \sum_{j=1}^{k} 1/j$ the $k$-th harmonic number. Then
$$\sum_{n=0}^{\infty} \frac{O_{n+1}}{(n+1)(2n+1)} = \frac{\pi^2}{6}$$
and
$$\sum_{n=0}^{\infty} \frac{C_n H_{n+1}}{4^n (n+1)} = 8 - \frac{2\pi^2}{3}.$$

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 4, identities (8) and (9)
(`integers-2025-A18-thm-4`). -/
public theorem tsum_odd_harmonic_div_and_catalan_mul_harmonic_special :
    ∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), 1 / (2 * (j : ℝ) + 1)) / (((n : ℝ) + 1) * (2 * n + 1)) =
        Real.pi ^ 2 / 6 ∧
      ∑' n : ℕ, (catalan n : ℝ) / 4 ^ n * (harmonic (n + 1) : ℝ) / ((n : ℝ) + 1) =
        8 - 2 * Real.pi ^ 2 / 3 := by
  constructor
  · have h := derivative_series (z := 1 / 2) (by norm_num)
    have hr : (∑' n : ℕ, (-1 / ((1 / 2 : ℂ) + n) ^ 2 +
        1 / (1 / 2 + n + 1 / 2) ^ 2)) = -2 * riemannZeta 2 := by
      calc
        _ = ∑' n : ℕ, (1 / ((n : ℂ) + 1) ^ 2 - 1 / ((n : ℂ) + 1 / 2) ^ 2) :=
          tsum_congr fun n ↦ by ring
        _ = _ := by simpa using (harmonic_nat_sub_half_values 0).2.1
    have ht (n : ℕ) : -term n (1 / 2) *
        (1 / (1 / 2) + ∑ j ∈ Icc 1 n, 1 / ((1 / 2 : ℂ) + j)) =
          -4 * ((∑ j ∈ range (n + 1), 1 / (2 * (j : ℂ) + 1)) /
            (((n : ℂ) + 1) * (2 * n + 1))) := by
      rw [term_half, weight_half]
      ring
    simp_rw [ht] at h
    rw [tsum_mul_left, hr, riemannZeta_two] at h
    apply Complex.ofReal_injective
    push_cast [Complex.ofReal_tsum]
    linear_combination -h / 4
  · have h := derivative_series (z := 1) (by norm_num)
    have hr : (∑' n : ℕ, (-1 / ((1 : ℂ) + n) ^ 2 +
        1 / (1 + n + 1 / 2) ^ 2)) = 2 * riemannZeta 2 - 4 := by
      calc
        _ = -(∑' n : ℕ, (1 / ((n : ℂ) + 1) ^ 2 -
            1 / ((n : ℂ) + 1 + 1 / 2) ^ 2)) := by
          rw [← tsum_neg]
          exact tsum_congr fun n ↦ by ring
        _ = _ := by
          have hv := (harmonic_nat_sub_half_values 1).2.1
          norm_num at hv ⊢
          rw [hv]
          ring
    have ht (n : ℕ) : -term n 1 *
        (1 / 1 + ∑ j ∈ Icc 1 n, 1 / (1 + (j : ℂ))) =
          -((catalan n : ℂ) / 4 ^ n * (harmonic (n + 1) : ℂ) / ((n : ℂ) + 1)) := by
      rw [term_one, weight_one]
      ring
    simp_rw [ht] at h
    rw [tsum_neg, hr, riemannZeta_two] at h
    apply Complex.ofReal_injective
    push_cast [Complex.ofReal_tsum]
    linear_combination -h

end

end MetaMathlibExt
