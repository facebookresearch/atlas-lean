/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.Complex.LocallyUniformLimit
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.Analysis.HalfIntegerHarmonic
import MathlibExt.Analysis.OddWeightedCatalanSeries

/-!
# Special values of the odd-weighted Catalan–harmonic series

Differentiate the odd-weighted Catalan series in its binomial parameter to evaluate
the two ordinary harmonic series and the odd harmonic series. The reflection and
duplication formulas for digamma, followed by its recurrence, evaluate the derivatives.

Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18 (primary text: arXiv:2410.22343),
Theorem 6, particular cases and identity (14).
-/

namespace MetaMathlibExt

open Filter Finset Topology

private noncomputable def weightedTerm (n : ℕ) (z : ℂ) : ℂ :=
  (2 * (n : ℂ) + 1) * catalan n /
    (4 ^ n * z * ∏ j ∈ Icc 1 n, (z + j) / j)

private lemma weightedTerm_hasDerivAt (n : ℕ) (z : ℂ) (hz : 0 < z.re) :
    HasDerivAt (weightedTerm n)
      (-weightedTerm n z * (1 / z + ∑ j ∈ Icc 1 n, 1 / (z + j))) z := by
  have hzne : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hjne (j : ℕ) : z + j ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at h0
    linarith [Nat.cast_nonneg (α := ℝ) j]
  let B (w : ℂ) := ∏ j ∈ Icc 1 n, (w + j) / j
  have hB : B z ≠ 0 := prod_ne_zero_iff.mpr fun j hj ↦
    div_ne_zero (hjne j) (by
        have hjpos : 0 < j := (mem_Icc.mp hj).1
        exact_mod_cast hjpos.ne')
  have hdj (j : ℕ) : HasDerivAt (fun w : ℂ ↦ (w + j) / j) (1 / j) z :=
    ((hasDerivAt_id z).add_const (j : ℂ)).div_const (j : ℂ)
  have hdB : DifferentiableAt ℂ B z :=
    (HasDerivAt.fun_finsetProd fun j _ ↦ hdj j).differentiableAt
  have hlog : deriv B z / B z = ∑ j ∈ Icc 1 n, 1 / (z + j) := by
    change logDeriv B z = _
    rw [logDeriv_fun_prod (f := fun (j : ℕ) (w : ℂ) ↦ (w + j) / j) (s := Icc 1 n) (x := z)
      (fun j hj ↦
      div_ne_zero (hjne j) (by
        have hjpos : 0 < j := (mem_Icc.mp hj).1
        exact_mod_cast hjpos.ne'))
      (fun j _ ↦ (hdj j).differentiableAt)]
    apply sum_congr rfl
    intro j hj
    rw [logDeriv_apply, (hdj j).deriv]
    have hj0 : (j : ℂ) ≠ 0 := by have hjpos : 0 < j := (mem_Icc.mp hj).1; exact_mod_cast hjpos.ne'
    field_simp
  have hd := ((hasDerivAt_const z ((2 * (n : ℂ) + 1) * catalan n / 4 ^ n)).div
    (hasDerivAt_id z) hzne).div hdB.hasDerivAt hB
  convert hd using 1
  · ext w
    dsimp [weightedTerm, B]
    ring
  · dsimp [weightedTerm]
    rw [div_eq_iff hB] at hlog
    rw [hlog]
    dsimp [B]
    field_simp
    ring

private lemma weightedTerm_norm_le (n : ℕ) (a : ℝ) (ha : 0 < a)
    (z : ℂ) (hz : a ≤ z.re) : ‖weightedTerm n z‖ ≤ ‖weightedTerm n a‖ := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hprod : (∏ j ∈ Icc 1 n, ((a : ℂ) + j) / j) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    have hjpos : 0 < j := (mem_Icc.mp hj).1
    apply div_ne_zero
    · have heq : (a : ℂ) + j = ((a + (j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [heq]
      exact_mod_cast (by positivity : (a + (j : ℝ)) ≠ 0)
    · exact_mod_cast hjpos.ne'
  have hden : 0 < ‖(4 : ℂ) ^ n * a * ∏ j ∈ Icc 1 n, ((a : ℂ) + j) / j‖ :=
    norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ha0) hprod)
  unfold weightedTerm
  rw [norm_div, norm_div]
  apply div_le_div_of_nonneg_left (norm_nonneg _) hden
  simp only [norm_mul, norm_prod, norm_div]
  gcongr
  · rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact hz.trans (Complex.re_le_norm z)
  · have heq : (a : ℂ) + x = ((a + (x : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h := Complex.re_le_norm (z + x)
    simp only [Complex.add_re, Complex.natCast_re] at h
    linarith

private lemma weightedTerm_summable_norm (a : ℝ) (ha : 1 / 2 < a) :
    Summable fun n : ℕ ↦ ‖weightedTerm n a‖ := by
  have h := (summable_odd_mul_catalan_div_four_pow_mul_binom
    (z := (a : ℂ)) (by simpa using ha)).div_const (a : ℂ)
  have heq (n : ℕ) :
      ((2 * (n : ℂ) + 1) * catalan n /
        (4 ^ n * ∏ j ∈ Icc 1 n, ((a : ℂ) + j) / j)) / a = weightedTerm n a := by
    unfold weightedTerm
    ring
  simpa only [heq] using h.norm

private lemma digamma_differentiable_pos (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.digamma z := by
  apply (Complex.analyticAt_digamma z ?_).differentiableAt
  intro m hm
  have hh := congrArg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at hh
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma weightedTerm_derivative_sum (z : ℂ) (hz : 1 / 2 < z.re) :
    HasSum (fun n : ℕ ↦ -weightedTerm n z *
      (1 / z + ∑ j ∈ Icc 1 n, 1 / (z + j)))
      (2 * (deriv Complex.digamma z - deriv Complex.digamma (z - 1 / 2))) := by
  let a : ℝ := (z.re + 1 / 2) / 2
  have ha : 1 / 2 < a := by dsimp [a]; linarith
  let U : Set ℂ := {w | a < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hzU : z ∈ U := by dsimp [U, a]; linarith
  have h := Complex.hasSum_deriv_of_summable_norm
    (weightedTerm_summable_norm a ha)
    (fun n w hw ↦ by
      have hw0 : 0 < w.re := by dsimp [U] at hw; linarith
      exact (weightedTerm_hasDerivAt n w hw0).differentiableAt.differentiableWithinAt)
    hU (fun n w hw ↦ weightedTerm_norm_le n a (by linarith) w (le_of_lt hw)) hzU
  have heq : (fun w : ℂ ↦ ∑' n : ℕ, weightedTerm n w) =ᶠ[𝓝 z]
      (fun w ↦ 2 * (Complex.digamma w - Complex.digamma (w - 1 / 2))) := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    have hw' : 1 / 2 < w.re := by dsimp [U] at hw; linarith
    have hw0 : w ≠ 0 := by intro h0; simp [h0] at hw'; norm_num at hw'
    have hs := tsum_odd_mul_catalan_div_four_pow_mul_binom hw'
    calc
      _ = (∑' n : ℕ, (2 * (n : ℂ) + 1) * catalan n /
          (4 ^ n * ∏ j ∈ Icc 1 n, (w + j) / j)) / w := by
        rw [← tsum_div_const]
        exact tsum_congr fun n ↦ by unfold weightedTerm; ring
      _ = _ := by rw [hs]; field_simp
  have hd := ((digamma_differentiable_pos z (by linarith)).hasDerivAt.sub
    (((digamma_differentiable_pos (z - 1 / 2) (by simp; linarith)).hasDerivAt).comp z
      ((hasDerivAt_id z).sub_const (1 / 2 : ℂ)))).const_mul 2
  have hderiv : deriv (fun w : ℂ ↦ ∑' n : ℕ, weightedTerm n w) z =
      2 * (deriv Complex.digamma z - deriv Complex.digamma (z - 1 / 2)) := by
    rw [heq.deriv_eq]
    simpa only [Function.comp_apply, Pi.sub_apply, id_eq, mul_one] using hd.deriv
  simpa only [(weightedTerm_hasDerivAt _ _ (by linarith : 0 < z.re)).deriv, hderiv] using h

private lemma digamma_deriv_add_one (z : ℂ) (hz : 0 < z.re) :
    deriv Complex.digamma (z + 1) = deriv Complex.digamma z - 1 / z ^ 2 := by
  have heq : (fun w : ℂ ↦ Complex.digamma (w + 1)) =ᶠ[𝓝 z]
      (fun w ↦ Complex.digamma w + w⁻¹) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    apply Complex.digamma_apply_add_one
    intro m hm
    have hh := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hl : HasDerivAt (fun w : ℂ ↦ Complex.digamma (w + 1))
      (deriv Complex.digamma (z + 1)) z := by
    convert!
      (digamma_differentiable_pos (z + 1) (by simp; linarith)).hasDerivAt.comp z
        ((hasDerivAt_id z).add_const 1) using 1; simp
  have hr : HasDerivAt (fun w : ℂ ↦ Complex.digamma w + w⁻¹)
      (deriv Complex.digamma z - 1 / z ^ 2) z := by
    convert (digamma_differentiable_pos z hz).hasDerivAt.fun_add
      (hasDerivAt_inv hz0) using 1; ring
  rw [← hl.deriv, ← hr.deriv]
  exact heq.deriv_eq

private lemma digamma_deriv_half :
    deriv Complex.digamma (1 / 2) = (Real.pi : ℂ) ^ 2 / 2 := by
  let U : Set ℂ := {w | 0 < w.re ∧ w.re < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hzU : (1 / 2 : ℂ) ∈ U := by norm_num [U]
  have heq : (fun w : ℂ ↦ Complex.digamma (1 - w)) =ᶠ[𝓝 (1 / 2 : ℂ)]
      (fun w ↦ Complex.digamma w + (Real.pi : ℂ) * Complex.cot (Real.pi * w)) := by
    filter_upwards [hU.mem_nhds hzU] with w hw
    apply Complex.digamma_one_sub
    intro m hm
    have h0 : (0 : ℝ) < m := by simpa [hm] using hw.1
    have h1 : (m : ℝ) < 1 := by simpa [hm] using hw.2
    have h0' : (0 : ℤ) < m := by exact_mod_cast h0
    have h1' : m < (1 : ℤ) := by exact_mod_cast h1
    omega
  have hc : HasDerivAt Complex.cot (-1) ((Real.pi : ℂ) / 2) := by
    convert (Complex.hasDerivAt_cos ((Real.pi : ℂ) / 2)).div
      (Complex.hasDerivAt_sin ((Real.pi : ℂ) / 2)) (by simp) using 1
    · rfl
    · simp
  have hd := digamma_differentiable_pos (1 / 2) (by norm_num)
  have hl : HasDerivAt (fun w : ℂ ↦ Complex.digamma (1 - w))
      (-deriv Complex.digamma (1 / 2)) (1 / 2) := by
    convert! HasDerivAt.comp_of_eq (1 / 2) hd.hasDerivAt ((hasDerivAt_id (1 / 2 : ℂ)).const_sub 1)
      (by norm_num) using 1; simp
  have hr : HasDerivAt (fun w : ℂ ↦ Complex.digamma w +
      (Real.pi : ℂ) * Complex.cot (Real.pi * w))
      (deriv Complex.digamma (1 / 2) - (Real.pi : ℂ) ^ 2) (1 / 2) := by
    have hc' : HasDerivAt (fun w : ℂ ↦ Complex.cot (Real.pi * w))
        (-(Real.pi : ℂ)) (1 / 2) := by
      convert! HasDerivAt.comp_of_eq (1 / 2) hc
        ((hasDerivAt_id (1 / 2 : ℂ)).const_mul (Real.pi : ℂ))
          (by simp [id_eq]; ring) using 1; simp
    convert hd.hasDerivAt.fun_add (hc'.const_mul (Real.pi : ℂ)) using 1; ring
  have h : -deriv Complex.digamma (1 / 2) =
      deriv Complex.digamma (1 / 2) - (Real.pi : ℂ) ^ 2 := by
    rw [← hl.deriv, ← hr.deriv]
    exact heq.deriv_eq
  linear_combination -(1 / 2 : ℂ) * h

private lemma digamma_deriv_one :
    deriv Complex.digamma 1 = (Real.pi : ℂ) ^ 2 / 6 := by
  have heq : (fun w : ℂ ↦ Complex.digamma (2 * w)) =ᶠ[𝓝 (1 / 2 : ℂ)]
      (fun w ↦ (1 / 2) * (Complex.digamma w + Complex.digamma (w + 1 / 2)) +
        Complex.log 2) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)] with w hw
    apply Complex.digamma_two_mul
    intro m hm
    have hh := congrArg Complex.re hm
    norm_num [Complex.mul_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdh := (digamma_differentiable_pos (1 / 2) (by norm_num)).hasDerivAt
  have hd1 := (digamma_differentiable_pos 1 (by norm_num)).hasDerivAt
  have hl : HasDerivAt (fun w : ℂ ↦ Complex.digamma (2 * w))
      (2 * deriv Complex.digamma 1) (1 / 2) := by
    convert HasDerivAt.comp_of_eq (1 / 2) hd1 ((hasDerivAt_id (1 / 2 : ℂ)).const_mul 2)
      (by norm_num) using 1
    · rfl
    · ring
  have hr : HasDerivAt (fun w : ℂ ↦ (1 / 2) *
      (Complex.digamma w + Complex.digamma (w + 1 / 2)) + Complex.log 2)
      ((1 / 2) * (deriv Complex.digamma (1 / 2) + deriv Complex.digamma 1))
      (1 / 2) := by
    have hd1' : HasDerivAt (fun w : ℂ ↦ Complex.digamma (w + 1 / 2))
        (deriv Complex.digamma 1) (1 / 2) := by
      convert! HasDerivAt.comp_of_eq (1 / 2) hd1 ((hasDerivAt_id (1 / 2 : ℂ)).add_const (1 / 2))
        (by norm_num) using 1; simp
    exact ((hdh.fun_add hd1').const_mul (1 / 2)).add_const (Complex.log 2)
  have h : 2 * deriv Complex.digamma 1 =
      (1 / 2) * (deriv Complex.digamma (1 / 2) + deriv Complex.digamma 1) := by
    rw [← hl.deriv, ← hr.deriv]
    exact heq.deriv_eq
  rw [digamma_deriv_half] at h
  linear_combination (2 / 3 : ℂ) * h

private lemma digamma_deriv_three_halves :
    deriv Complex.digamma (3 / 2) = (Real.pi : ℂ) ^ 2 / 2 - 4 := by
  have h := digamma_deriv_add_one (1 / 2) (by norm_num)
  norm_num only [show (1 / 2 + 1 : ℂ) = 3 / 2 by norm_num] at h
  rw [digamma_deriv_half] at h
  simpa using h

private lemma positive_product_ratio (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (∏ j ∈ range n, ((a : ℂ) + (j + 1 : ℕ)) / ((a : ℂ) + j)) =
      ((a : ℂ) + n) / a := by
  let u (j : ℕ) : ℂˣ := Units.mk0 ((a : ℂ) + j) (by
    have heq : (a : ℂ) + j = ((a + (j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [heq]
    exact_mod_cast (by positivity : a + (j : ℝ) ≠ 0))
  simpa [u] using congrArg (fun v : ℂˣ ↦ (v : ℂ)) (prod_range_div u n)

private lemma product_index_shift (f : ℕ → ℂ) (n : ℕ) :
    (∏ j ∈ Icc 1 n, f j) = ∏ j ∈ range n, f (j + 1) := by
  rw [range_eq_Ico, prod_Ico_add' f 0 n 1]
  simp only [zero_add, Ico_add_one_right_eq_Icc]

private lemma reciprocal_index_shift (z : ℂ) (n : ℕ) :
    1 / z + ∑ j ∈ Icc 1 n, 1 / (z + j) =
      ∑ j ∈ range (n + 1), 1 / (z + j) := by
  rw [sum_range_succ']
  have h : (∑ j ∈ Icc 1 n, 1 / (z + j)) =
      ∑ j ∈ range n, 1 / (z + (j + 1 : ℕ)) := by
    rw [range_eq_Ico, sum_Ico_add' (fun j : ℕ ↦ 1 / (z + j)) 0 n 1]
    simp only [zero_add, Ico_add_one_right_eq_Icc]
  rw [h]
  simp only [Nat.cast_zero, add_zero]
  ring

private lemma weightedTerm_one_two (n : ℕ) :
    weightedTerm n 1 = (2 * (n : ℂ) + 1) / ((n : ℂ) + 1) * catalan n / 4 ^ n ∧
      weightedTerm n 2 = (2 * (n : ℂ) + 1) /
        (((n : ℂ) + 2) * ((n : ℂ) + 1)) * catalan n / 4 ^ n := by
  have h1 : (∏ j ∈ Icc 1 n, (1 + j : ℂ) / j) = (n : ℂ) + 1 := by
    rw [product_index_shift]
    have h := positive_product_ratio 1 (by norm_num) n
    simpa only [Complex.ofReal_one, Nat.cast_add, Nat.cast_one, div_one, add_comm,
      add_left_comm, add_assoc] using h
  have h2 : (∏ j ∈ Icc 1 n, (2 + j : ℂ) / j) =
      ((n : ℂ) + 2) / 2 * ((n : ℂ) + 1) := by
    have heq (j : ℕ) (hj : j ∈ Icc 1 n) :
        (2 + j : ℂ) / j = ((2 + j) / (1 + j)) * ((1 + j) / j) := by
      have hj1 : (1 + j : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : 1 + j ≠ 0)
      field_simp
    rw [prod_congr rfl heq, prod_mul_distrib, h1, product_index_shift]
    have h := positive_product_ratio 2 (by norm_num) n
    congr 1
    simpa only [Complex.ofReal_ofNat, Nat.cast_add, Nat.cast_one, add_comm,
      add_left_comm, add_assoc, one_add_one_eq_two] using h
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hfour : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · unfold weightedTerm
    rw [h1]
    field_simp
  · unfold weightedTerm
    rw [h2]
    field_simp

private lemma weightedTerm_three_halves (n : ℕ) :
    weightedTerm n (3 / 2) = 2 / (((n : ℂ) + 1) * (2 * n + 3)) := by
  have hB : (4 : ℂ) ^ n * (∏ j ∈ Icc 1 n, (3 / 2 + j : ℂ) / j) =
      (n.centralBinom : ℂ) * (2 * n + 1) * (2 * n + 3) / 3 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hr : ((n : ℂ) + 1) * (n + 1).centralBinom =
          2 * (2 * (n : ℂ) + 1) * n.centralBinom := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      push_cast
      have hre : ((n + 1).centralBinom : ℂ) =
          2 * (2 * (n : ℂ) + 1) * n.centralBinom / ((n : ℂ) + 1) :=
        (eq_div_iff hn).mpr (by simpa only [mul_comm] using hr)
      rw [hre]
      calc
        _ = (4 ^ n * ∏ j ∈ Icc 1 n, (3 / 2 + j : ℂ) / j) *
            (4 * (3 / 2 + (n + 1)) / (n + 1)) := by ring
        _ = _ := by rw [ih]; ring
  have hc : ((n : ℂ) + 1) * catalan n = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h1 : 2 * (n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  have h3 : 2 * (n : ℂ) + 3 ≠ 0 := by
    exact_mod_cast (by omega : 2 * n + 3 ≠ 0)
  have hcb : (n.centralBinom : ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos n).ne'
  unfold weightedTerm
  have hd :
      4 ^ n * (3 / 2 : ℂ) * (∏ j ∈ Icc 1 n, (3 / 2 + j : ℂ) / j) =
      (3 / 2 : ℂ) * (4 ^ n * ∏ j ∈ Icc 1 n, (3 / 2 + j : ℂ) / j) := by ring
  have hcat : (catalan n : ℂ) = n.centralBinom / ((n : ℂ) + 1) :=
    (eq_div_iff hn).mpr (by simpa only [mul_comm] using hc)
  rw [hd, hB, hcat]
  field_simp

private lemma reciprocal_harmonic (n : ℕ) :
    (1 / 1 + ∑ j ∈ Icc 1 n, 1 / (1 + (j : ℂ))) = (harmonic (n + 1) : ℂ) ∧
      (1 / 2 + ∑ j ∈ Icc 1 n, 1 / (2 + (j : ℂ))) = (harmonic (n + 2) : ℂ) - 1 ∧
      (1 / (3 / 2) + ∑ j ∈ Icc 1 n, 1 / (3 / 2 + (j : ℂ))) =
        2 * (∑ j ∈ range (n + 2), 1 / (2 * (j : ℂ) + 1)) - 2 := by
  simp only [reciprocal_index_shift]
  constructor
  · simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one,
      Rat.cast_natCast, Nat.cast_add, Nat.cast_one, one_div, add_comm]
  constructor
  · have h : (harmonic (n + 2) : ℂ) =
        1 + ∑ j ∈ range (n + 1), 1 / (2 + (j : ℂ)) := by
      rw [harmonic, sum_range_succ']
      push_cast
      simp only [inv_one]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [one_div]
      congr 1
      ring
    rw [h]
    ring
  · rw [sum_range_succ' (fun j : ℕ ↦ 1 / (2 * (j : ℂ) + 1))]
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one]
    rw [mul_add, mul_one, add_sub_cancel_right, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj0 : (3 / 2 + j : ℂ) ≠ 0 := by
      have heq : (3 / 2 + j : ℂ) = ((3 / 2 + (j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [heq]
      exact_mod_cast (by positivity : (3 / 2 + (j : ℝ)) ≠ 0)
    have hj1 : (2 * ((j : ℂ) + 1) + 1) ≠ 0 := by
      exact_mod_cast (by omega : 2 * (j + 1) + 1 ≠ 0)
    have hj32 : (3 + 2 * (j : ℂ)) ≠ 0 := by
      exact_mod_cast (by omega : 3 + 2 * j ≠ 0)
    field_simp [hj32]
    ring

private lemma weightedTerm_hasSum (z : ℂ) (hz : 1 / 2 < z.re) :
    HasSum (fun n : ℕ ↦ weightedTerm n z)
      (2 * (Complex.digamma z - Complex.digamma (z - 1 / 2))) := by
  have h := (summable_odd_mul_catalan_div_four_pow_mul_binom hz).hasSum
  rw [tsum_odd_mul_catalan_div_four_pow_mul_binom hz] at h
  have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz; norm_num at hz
  convert h.div_const z using 1
  · ext n
    unfold weightedTerm
    ring
  · field_simp

private lemma first_harmonic_hasSum :
    HasSum (fun n : ℕ ↦ (2 * (n : ℂ) + 1) / ((n : ℂ) + 1) * catalan n *
      (harmonic (n + 1) : ℂ) / 4 ^ n) (2 * (Real.pi : ℂ) ^ 2 / 3) := by
  have h := (weightedTerm_derivative_sum 1 (by norm_num)).neg
  simp only [neg_mul, neg_neg, (weightedTerm_one_two _).1, (reciprocal_harmonic _).1] at h
  have heq : (1 - 1 / 2 : ℂ) = 1 / 2 := by norm_num
  rw [heq, digamma_deriv_one, digamma_deriv_half] at h
  convert h using 1
  · ext n
    ring
  · ring

private lemma second_harmonic_hasSum :
    HasSum (fun n : ℕ ↦ (2 * (n : ℂ) + 1) /
      (((n : ℂ) + 2) * ((n : ℂ) + 1)) * catalan n * (harmonic (n + 2) : ℂ) / 4 ^ n)
      (2 * (Real.pi : ℂ) ^ 2 / 3 + 4 * Complex.log 2 - 8) := by
  have hd2 : deriv Complex.digamma 2 = (Real.pi : ℂ) ^ 2 / 6 - 1 := by
    have h := digamma_deriv_add_one 1 (by norm_num)
    norm_num only [one_add_one_eq_two, one_pow, div_one] at h
    rw [digamma_deriv_one] at h
    exact h
  have hD := (weightedTerm_derivative_sum 2 (by norm_num)).neg
  have hU := weightedTerm_hasSum 2 (by norm_num)
  have hh := (harmonic_nat_sub_half_values 1).1
  norm_num only [Finset.sum_range_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_add,
    div_one, show (1 + 1 / 2 : ℂ) = 3 / 2 by norm_num] at hh
  have hψ : Complex.digamma 2 - Complex.digamma (3 / 2) = 2 * Complex.log 2 - 1 := by
    have h := Complex.digamma_nat_add_one 1
    norm_num [harmonic] at h
    linear_combination h - hh
  rw [show (2 - 1 / 2 : ℂ) = 3 / 2 by norm_num, digamma_deriv_three_halves, hd2] at hD
  rw [show (2 - 1 / 2 : ℂ) = 3 / 2 by norm_num, hψ] at hU
  have h := hD.add hU
  simp only [neg_mul, neg_neg, (weightedTerm_one_two _).2,
    (reciprocal_harmonic _).2.1] at h
  convert h using 1
  · ext n
    ring
  · ring

private lemma odd_harmonic_hasSum :
    HasSum (fun n : ℕ ↦ (∑ j ∈ range (n + 2), 1 / (2 * (j : ℂ) + 1)) /
      (((n : ℂ) + 1) * (2 * n + 3)))
      (4 - 2 * Complex.log 2 - (Real.pi : ℂ) ^ 2 / 6) := by
  have hD := (weightedTerm_derivative_sum (3 / 2) (by norm_num)).neg
  have hU := weightedTerm_hasSum (3 / 2) (by norm_num)
  have hh := (harmonic_nat_sub_half_values 1).1
  norm_num only [Finset.sum_range_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_add,
    div_one, show (1 + 1 / 2 : ℂ) = 3 / 2 by norm_num] at hh
  have hψ : Complex.digamma (3 / 2) - Complex.digamma 1 = 2 - 2 * Complex.log 2 := by
    rw [Complex.digamma_one]
    linear_combination hh
  rw [show (3 / 2 - 1 / 2 : ℂ) = 1 by norm_num, digamma_deriv_three_halves, digamma_deriv_one] at hD
  rw [show (3 / 2 - 1 / 2 : ℂ) = 1 by norm_num, hψ] at hU
  have h := (hD.add (hU.mul_left 2)).div_const 4
  simp only [neg_mul, neg_neg, weightedTerm_three_halves, (reciprocal_harmonic _).2.2] at h
  convert h using 1
  · ext n
    ring
  · ring

@[expose] public section

/-- **Special values of the odd-weighted Catalan–harmonic series.** Let $C_n$ be the $n$-th
Catalan number, $H_n = \sum_{k=1}^{n} \frac1k$ the $n$-th harmonic number and
$O_n = \sum_{k=1}^{n} \frac{1}{2k-1}$ the $n$-th odd harmonic number. Then
$$
\sum_{n \ge 0} \frac{2n+1}{n+1} \cdot \frac{C_n H_{n+1}}{4^n} = \frac{2\pi^2}{3}, \qquad
\sum_{n \ge 0} \frac{2n+1}{(n+2)(n+1)} \cdot \frac{C_n H_{n+2}}{4^n} =
\frac{2\pi^2}{3} + 4 \ln 2 - 8,
$$
and
$$
\sum_{n \ge 0} \frac{O_{n+2}}{(n+1)(2n+3)} = 4 - 2 \ln 2 - \frac{\pi^2}{6}.
$$

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 6, particular cases and identity (14)
(`integers-2025-A18-thm-6`). -/
public theorem tsum_odd_mul_catalan_mul_harmonic_special :
    ∑' n : ℕ, (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * catalan n * (harmonic (n + 1) : ℝ) / 4 ^ n =
        2 * Real.pi ^ 2 / 3 ∧
      ∑' n : ℕ, (2 * (n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) * catalan n *
          (harmonic (n + 2) : ℝ) / 4 ^ n =
        2 * Real.pi ^ 2 / 3 + 4 * Real.log 2 - 8 ∧
      ∑' n : ℕ, (∑ j ∈ Finset.range (n + 2), 1 / (2 * (j : ℝ) + 1)) /
          (((n : ℝ) + 1) * (2 * n + 3)) =
        4 - 2 * Real.log 2 - Real.pi ^ 2 / 6
    := by
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    push_cast
    exact first_harmonic_hasSum.tsum_eq
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    push_cast
    rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    exact second_harmonic_hasSum.tsum_eq
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    push_cast
    rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    exact odd_harmonic_hasSum.tsum_eq

end

end MetaMathlibExt
