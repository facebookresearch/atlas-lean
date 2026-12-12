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
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.CatalanDigammaSeries
import MathlibExt.Analysis.OddWeightedCatalanSeries


/-!
# Special values of the n-weighted Catalan–harmonic series

The n-weighted Catalan series is differentiated in its binomial parameter.
Its values and derivatives at one and three halves give the two harmonic series.

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 7, particular cases and identity (16).
-/

open Filter Finset
open scoped Topology

namespace MetaMathlibExt

private noncomputable def seriesTerm (n : ℕ) (z : ℂ) : ℂ :=
  (n : ℂ) * catalan n / (4 ^ n * ∏ j ∈ Icc 1 n, (z + j) / j)

private noncomputable def majorant (n : ℕ) : ℝ :=
  ‖(2 * (n : ℂ) + 1) * catalan n /
    (4 ^ n * ∏ j ∈ Icc 1 n, ((3 / 4 : ℂ) + j) / j)‖

private lemma summable_majorant : Summable majorant := by
  exact (summable_odd_mul_catalan_div_four_pow_mul_binom
    (z := (3 / 4 : ℂ)) (by norm_num)).norm

private lemma seriesTerm_bound (n : ℕ) (z : ℂ) (hz : 3 / 4 < z.re) :
    ‖seriesTerm n z‖ ≤ majorant n := by
  have hden :
      ‖(4 : ℂ) ^ n * ∏ j ∈ Icc 1 n, ((3 / 4 : ℂ) + j) / j‖ ≤
        ‖(4 : ℂ) ^ n * ∏ j ∈ Icc 1 n, (z + j) / j‖ := by
    simp only [norm_mul, norm_prod, norm_div]
    gcongr with j hj
    have h := Complex.re_le_norm (z + j)
    simp only [Complex.add_re, Complex.natCast_re] at h
    have he : (3 / 4 : ℂ) + j = ((3 / 4 + (j : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [he, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hpos : 0 < ‖(4 : ℂ) ^ n * ∏ j ∈ Icc 1 n, ((3 / 4 : ℂ) + j) / j‖ := by
    apply norm_pos_iff.mpr
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (prod_ne_zero_iff.mpr ?_)
    intro j hj
    refine div_ne_zero ?_ (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hj).1))
    intro he
    have := congrArg Complex.re he
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold seriesTerm majorant
  simp only [norm_div]
  apply div_le_div₀ (norm_nonneg _) ?_ hpos hden
  simp only [norm_mul]
  have he : 2 * (n : ℂ) + 1 = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_natCast]
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma seriesTerm_hasDeriv (n : ℕ) (z : ℂ) (hz : 0 < z.re) :
    HasDerivAt (seriesTerm n)
      (-seriesTerm n z * ∑ j ∈ Icc 1 n, 1 / (z + j)) z := by
  let p : ℂ → ℂ := fun w => ∏ j ∈ Icc 1 n, (w + j) / j
  have hnz : ∀ j : ℕ, z + j ≠ 0 := by
    intro j he
    have := congrArg Complex.re he
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hjnz : ∀ j ∈ Icc 1 n, (j : ℂ) ≠ 0 := by
    intro j hj
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hj).1)
  have hpd : DifferentiableAt ℂ p z :=
    DifferentiableAt.fun_finsetProd fun j hj =>
      ((differentiableAt_id.add_const (j : ℂ)).div_const (j : ℂ))
  have hpn : p z ≠ 0 := prod_ne_zero_iff.mpr fun j hj => div_ne_zero (hnz j) (hjnz j hj)
  have hlog : logDeriv p z = ∑ j ∈ Icc 1 n, 1 / (z + j) := by
    change logDeriv (fun w : ℂ => ∏ j ∈ Icc 1 n, (w + j) / j) z = _
    rw [logDeriv_fun_prod (f := fun (j : ℕ) (w : ℂ) => (w + j) / j)
      (fun j hj => div_ne_zero (hnz j) (hjnz j hj))
      (fun j hj => ((differentiableAt_id.add_const (j : ℂ)).div_const (j : ℂ)))]
    apply sum_congr rfl
    intro j hj
    rw [logDeriv_apply,
      (((hasDerivAt_id' z).add_const (j : ℂ)).div_const (j : ℂ)).deriv]
    field_simp [hjnz j hj, hnz j]
  have hpder : deriv p z = (∑ j ∈ Icc 1 n, 1 / (z + j)) * p z := by
    rw [logDeriv_apply, div_eq_iff hpn] at hlog
    exact hlog
  have hfour : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd := (hasDerivAt_const z ((n : ℂ) * catalan n)).div
    (hpd.hasDerivAt.const_mul ((4 : ℂ) ^ n)) (mul_ne_zero hfour hpn)
  convert hd using 1
  · rfl
  · change -(↑n * ↑(catalan n) / (4 ^ n * p z)) * _ = _
    rw [hpder]
    field_simp [hfour, hpn]
    ring

private lemma seriesTerm_derivative_sum (z : ℂ) (hz : 3 / 4 < z.re) :
    HasSum (fun n : ℕ => -seriesTerm n z * ∑ j ∈ Icc 1 n, 1 / (z + j))
      (deriv (fun w : ℂ => ∑' n : ℕ, seriesTerm n w) z) := by
  have h := Complex.hasSum_deriv_of_summable_norm summable_majorant
    (U := {w : ℂ | 3 / 4 < w.re}) (F := seriesTerm)
    (fun n w hw =>
      (seriesTerm_hasDeriv n w (by dsimp at hw; linarith)).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)
    (fun n w hw => seriesTerm_bound n w hw) hz
  simpa only [(seriesTerm_hasDeriv _ _ (by linarith : 0 < z.re)).deriv] using h

private lemma digamma_positive_hasDeriv (z : ℂ) (hz : 0 < z.re) :
    HasDerivAt Complex.digamma (deriv Complex.digamma z) z := by
  apply (Complex.analyticAt_digamma z ?_).differentiableAt.hasDerivAt
  intro m he
  have := congrArg Complex.re he
  simp only [Complex.neg_re, Complex.natCast_re] at this
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma digamma_derivative_half :
    deriv Complex.digamma (1 / 2) = (Real.pi : ℂ) ^ 2 / 2 := by
  have hd := digamma_positive_hasDeriv (1 / 2) (by norm_num)
  have hl := (digamma_positive_hasDeriv (1 - (1 / 2 : ℂ)) (by norm_num)).comp (1 / 2)
    ((hasDerivAt_id' (1 / 2 : ℂ)).const_sub 1)
  have hc : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z))
      (-(Real.pi : ℂ) ^ 2) (1 / 2) := by
    have hi := (hasDerivAt_id' (1 / 2 : ℂ)).const_mul (Real.pi : ℂ)
    have he : (Real.pi : ℂ) * (1 / 2) = (Real.pi : ℂ) / 2 := by ring
    have hs : Complex.sin ((Real.pi : ℂ) * (1 / 2)) ≠ 0 := by
      rw [he, Complex.sin_pi_div_two]
      norm_num
    have h := (((Complex.hasDerivAt_cos _).comp _ hi).div
      ((Complex.hasDerivAt_sin _).comp _ hi) hs).const_mul (Real.pi : ℂ)
    convert h using 1
    · rfl
    · simp only [Function.comp_apply]
      rw [he, Complex.sin_pi_div_two, Complex.cos_pi_div_two]
      ring
  have heq : (fun z : ℂ => Complex.digamma (1 - z)) =ᶠ[𝓝 (1 / 2 : ℂ)]
      (fun z : ℂ => Complex.digamma z + (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)) := by
    have hn : {z : ℂ | 0 < z.re ∧ z.re < 1} ∈ 𝓝 (1 / 2 : ℂ) :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds (by norm_num)
    filter_upwards [hn] with z hz
    apply Complex.digamma_one_sub
    intro m he
    have hr := congrArg Complex.re he
    simp only [Complex.intCast_re] at hr
    have h0 : 0 < (m : ℝ) := by linarith [hz.1]
    have h1 : (m : ℝ) < 1 := by linarith [hz.2]
    have h0' : (0 : ℤ) < m := by exact_mod_cast h0
    have h1' : m < (1 : ℤ) := by exact_mod_cast h1
    omega
  have he := (hl.congr_of_eventuallyEq heq.symm).unique (hd.add hc)
  norm_num at he
  linear_combination (-1 / 2 : ℂ) * he

private lemma digamma_derivative_one :
    deriv Complex.digamma 1 = (Real.pi : ℂ) ^ 2 / 6 := by
  have hhalf := digamma_positive_hasDeriv (1 / 2) (by norm_num)
  have hone := digamma_positive_hasDeriv ((1 / 2 : ℂ) + 1 / 2) (by norm_num)
  have hl := (digamma_positive_hasDeriv (2 * (1 / 2 : ℂ)) (by norm_num)).comp (1 / 2)
    ((hasDerivAt_id' (1 / 2 : ℂ)).const_mul 2)
  have hr := ((hhalf.add
    (hone.comp (h := fun w : ℂ => w + 1 / 2) (1 / 2)
      ((hasDerivAt_id' (1 / 2 : ℂ)).add_const (1 / 2)))).const_mul
      (1 / 2 : ℂ)).add_const (Complex.log 2)
  have heq : (fun z : ℂ => Complex.digamma (2 * z)) =ᶠ[𝓝 (1 / 2 : ℂ)]
      (fun z : ℂ => (1 / 2) * (Complex.digamma z + Complex.digamma (z + 1 / 2)) +
        Complex.log 2) := by
    have hn : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 / 2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn] with z hz
    apply Complex.digamma_two_mul
    intro m he
    have := congrArg Complex.re he
    simp only [Complex.mul_re, Complex.neg_re, Complex.natCast_re] at this
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have he := (hl.congr_of_eventuallyEq heq.symm).unique hr
  rw [digamma_derivative_half] at he
  norm_num at he
  linear_combination (2 / 3 : ℂ) * he

private lemma digamma_derivative_step (z : ℂ) (hz : 0 < z.re) :
    deriv Complex.digamma (z + 1) = deriv Complex.digamma z - 1 / z ^ 2 := by
  have hz0 : z ≠ 0 := by
    intro he
    simp only [he, Complex.zero_re] at hz
    linarith
  have hl := (digamma_positive_hasDeriv (z + 1)
    (by simpa using (by linarith : 0 < z.re + 1))).comp z
    ((hasDerivAt_id' z).add_const 1)
  have hr := (digamma_positive_hasDeriv z hz).add ((hasDerivAt_id' z).inv hz0)
  have heq : (fun w : ℂ => Complex.digamma (w + 1)) =ᶠ[𝓝 z]
      (fun w : ℂ => Complex.digamma w + w⁻¹) := by
    have hn : {w : ℂ | 0 < w.re} ∈ 𝓝 z :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
    filter_upwards [hn] with w hw
    apply Complex.digamma_apply_add_one
    intro m he
    have := congrArg Complex.re he
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa only [mul_one, sub_eq_add_neg, neg_div, one_div] using
    hl.unique (hr.congr_of_eventuallyEq heq)

private lemma series_derivative_value (z : ℂ) (hz : 3 / 4 < z.re) :
    deriv (fun w : ℂ => ∑' n : ℕ, seriesTerm n w) z =
      (2 * Complex.digamma z + 2 * z * deriv Complex.digamma z) -
        (Complex.digamma (z + 1 / 2) + Complex.digamma (z - 1 / 2) +
          z * (deriv Complex.digamma (z + 1 / 2) + deriv Complex.digamma (z - 1 / 2))) := by
  have hd := digamma_positive_hasDeriv z (by linarith)
  have hp := (digamma_positive_hasDeriv (z + 1 / 2)
    (by simp only [Complex.add_re]; norm_num; linarith)).comp z
      ((hasDerivAt_id' z).add_const (1 / 2))
  have hm := (digamma_positive_hasDeriv (z - 1 / 2)
    (by simp only [Complex.sub_re]; norm_num; linarith)).comp z
      ((hasDerivAt_id' z).sub_const (1 / 2))
  have hv := (((hasDerivAt_id' z).const_mul 2).mul hd).sub
    ((hasDerivAt_id' z).mul (hp.add hm))
  have heq : (fun w : ℂ => ∑' n : ℕ, seriesTerm n w) =ᶠ[𝓝 z]
      (fun w : ℂ => 2 * w * Complex.digamma w -
        w * (Complex.digamma (w + 1 / 2) + Complex.digamma (w - 1 / 2))) := by
    have hn : {w : ℂ | 1 / 2 < w.re} ∈ 𝓝 z :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by change (1 / 2 : ℝ) < z.re; linarith)
    filter_upwards [hn] with w hw
    exact tsum_nat_mul_catalan_div_four_pow_mul_binom hw
  convert (hv.congr_of_eventuallyEq heq).deriv using 1
  simp only [Pi.add_apply, Function.comp_apply]
  ring

private lemma series_value_one :
    ∑' n : ℕ, seriesTerm n 1 = 4 * Complex.log 2 - 2 := by
  have h := tsum_nat_mul_catalan_div_four_pow_mul_binom (z := 1) (by norm_num)
  change (∑' n : ℕ, seriesTerm n 1) = _ at h
  have ht := Complex.digamma_apply_add_one (1 / 2) (by
    intro m he
    have := congrArg Complex.re he
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m])
  norm_num at ht h
  rw [ht, Complex.digamma_one_half, Complex.digamma_one] at h
  convert h using 1
  ring

private lemma series_derivative_one :
    deriv (fun w : ℂ => ∑' n : ℕ, seriesTerm n w) 1 =
      4 * Complex.log 2 + 2 - 2 * (Real.pi : ℂ) ^ 2 / 3 := by
  have h := series_derivative_value 1 (by norm_num)
  have ht := Complex.digamma_apply_add_one (1 / 2) (by
    intro m he
    have := congrArg Complex.re he
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hd := digamma_derivative_step (1 / 2) (by norm_num)
  norm_num at ht hd h
  rw [ht, Complex.digamma_one_half, Complex.digamma_one,
    hd, digamma_derivative_half, digamma_derivative_one] at h
  convert h using 1
  ring

private lemma series_value_three_halves :
    ∑' n : ℕ, seriesTerm n (3 / 2) = 9 / 2 - 6 * Complex.log 2 := by
  have h := tsum_nat_mul_catalan_div_four_pow_mul_binom (z := 3 / 2) (by norm_num)
  change (∑' n : ℕ, seriesTerm n (3 / 2)) = _ at h
  have ht := Complex.digamma_apply_add_one (1 / 2) (by
    intro m he
    have := congrArg Complex.re he
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have ho := Complex.digamma_apply_add_one 1 (by
    intro m he
    have := congrArg Complex.re he
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m])
  norm_num at ht ho h
  rw [ht, ho, Complex.digamma_one_half, Complex.digamma_one] at h
  convert h using 1
  ring

private lemma series_derivative_three_halves :
    deriv (fun w : ℂ => ∑' n : ℕ, seriesTerm n w) (3 / 2) =
      (Real.pi : ℂ) ^ 2 - 15 / 2 - 4 * Complex.log 2 := by
  have h := series_derivative_value (3 / 2) (by norm_num)
  have ht := Complex.digamma_apply_add_one (1 / 2) (by
    intro m he
    have := congrArg Complex.re he
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have ho := Complex.digamma_apply_add_one 1 (by
    intro m he
    have := congrArg Complex.re he
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have hdt := digamma_derivative_step (1 / 2) (by norm_num)
  have hdo := digamma_derivative_step 1 (by norm_num)
  norm_num at ht ho hdt hdo h
  rw [ht, ho, Complex.digamma_one_half, Complex.digamma_one,
    hdt, hdo, digamma_derivative_half, digamma_derivative_one] at h
  convert h using 1
  ring

private lemma seriesTerm_one (n : ℕ) :
    seriesTerm n 1 = (n : ℂ) * catalan n / (4 ^ n * ((n : ℂ) + 1)) := by
  have hp := Finset.prod_range_div
    (fun j : ℕ => Units.mk0 ((j + 1 : ℕ) : ℂ) (by exact_mod_cast Nat.succ_ne_zero j)) n
  have hv := congrArg (fun u : ℂˣ => (u : ℂ)) hp
  simp only [Units.coe_prod, Units.val_div_eq_div_val, Units.val_mk0,
    Nat.cast_add, Nat.cast_one, zero_add, div_one] at hv
  have hi : (∏ j ∈ Icc 1 n, (1 + (j : ℂ)) / j) = (n : ℂ) + 1 := by
    rw [← Ico_add_one_right_eq_Icc]
    have ht := prod_Ico_add' (fun j : ℕ => (1 + (j : ℂ)) / j) 0 n (c := 1)
    simpa only [zero_add, Nat.cast_add, Nat.cast_one, range_eq_Ico, add_comm 1] using
      ht.symm.trans (by
        simpa only [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc,
          ← range_eq_Ico] using hv)
  rw [seriesTerm, hi]

private lemma seriesTerm_three_halves (n : ℕ) :
    seriesTerm n (3 / 2) =
      3 * (n : ℂ) / (((n : ℂ) + 1) * (2 * n + 1) * (2 * n + 3)) := by
  have hp : (3 : ℂ) * 4 ^ n * (∏ j ∈ Icc 1 n, ((3 / 2 : ℂ) + j) / j) =
      ((n : ℂ) + 1) * (2 * n + 1) * (2 * n + 3) * catalan n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hc : ((n : ℂ) + 2) * catalan (n + 1) =
          2 * (2 * (n : ℂ) + 1) * catalan n := by
        have h := Nat.succ_mul_centralBinom_succ n
        have h' : ((n : ℂ) + 1) * (n + 1).centralBinom =
            2 * (2 * (n : ℂ) + 1) * n.centralBinom := by exact_mod_cast h
        have h0 : ((n : ℂ) + 1) * catalan n = n.centralBinom := by
          exact_mod_cast succ_mul_catalan_eq_centralBinom n
        have h1 : ((n : ℂ) + 2) * catalan (n + 1) = (n + 1).centralBinom := by
          exact_mod_cast succ_mul_catalan_eq_centralBinom (n + 1)
        rw [← h0, ← h1] at h'
        apply mul_left_cancel₀ hn
        linear_combination h'
      rw [prod_Icc_succ_top (by omega : 1 ≤ n + 1), pow_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      calc
        _ = (4 * ((n : ℂ) + 5 / 2) / ((n : ℂ) + 1)) *
            (3 * 4 ^ n * ∏ j ∈ Icc 1 n, ((3 / 2 : ℂ) + j) / j) := by ring
        _ = (4 * ((n : ℂ) + 5 / 2) / ((n : ℂ) + 1)) *
            (((n : ℂ) + 1) * (2 * n + 1) * (2 * n + 3) * catalan n) := by rw [ih]
        _ = _ := by
          field_simp [hn]
          linear_combination -2 * (2 * (n : ℂ) + 3) * (2 * n + 5) * hc
  have hpn : (∏ j ∈ Icc 1 n, ((3 / 2 : ℂ) + j) / j) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    refine div_ne_zero ?_ (by exact_mod_cast Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hj).1)
    intro he
    have := congrArg Complex.re he
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  have h3 : 2 * (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : 2 * n + 3 ≠ 0)
  have hfour : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [seriesTerm, div_eq_div_iff (mul_ne_zero hfour hpn) (mul_ne_zero (mul_ne_zero h1 h2) h3)]
  linear_combination -(n : ℂ) * hp

private lemma harmonic_factor_one (n : ℕ) :
    (∑ j ∈ Icc 1 n, 1 / ((1 : ℂ) + j)) = (harmonic (n + 1) : ℂ) - 1 := by
  have ht := sum_Ico_add' (fun j : ℕ => 1 / ((1 : ℂ) + j)) 0 n (c := 1)
  have hh : (harmonic (n + 1) : ℂ) =
      (∑ j ∈ range n, 1 / ((j : ℂ) + 2)) + 1 := by
    rw [harmonic, sum_range_succ']
    push_cast
    simp only [add_assoc, one_add_one_eq_two, inv_one]
    simp only [one_div]
  rw [hh, add_sub_cancel_right, ← Ico_add_one_right_eq_Icc, ← ht]
  rw [← range_eq_Ico]
  apply sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, Nat.cast_one]
  congr 1
  ring

private lemma harmonic_factor_three_halves (n : ℕ) :
    (∑ j ∈ Icc 1 n, 1 / ((3 / 2 : ℂ) + j)) =
      2 * (∑ j ∈ range (n + 2), 1 / (2 * (j : ℂ) + 1)) - 8 / 3 := by
  have ht := sum_Ico_add' (fun j : ℕ => 1 / ((3 / 2 : ℂ) + j)) 0 n (c := 1)
  rw [← Ico_add_one_right_eq_Icc, ← ht, show n + 2 = 2 + n by omega, sum_range_add]
  simp only [← range_eq_Ico, Nat.cast_add, Nat.cast_one, mul_add]
  norm_num
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  field_simp
  ring

private lemma hasSum_nat_catalan_harmonic :
    HasSum (fun n : ℕ => (n : ℝ) * catalan n / 4 ^ n *
      (harmonic (n + 1) : ℝ) / ((n : ℝ) + 1)) (2 * Real.pi ^ 2 / 3 - 4) := by
  have hs : Summable (fun n : ℕ => seriesTerm n 1) :=
    summable_majorant.of_norm_bounded (fun n => seriesTerm_bound n 1 (by norm_num))
  have h0 : HasSum (fun n : ℕ => seriesTerm n 1) (4 * Complex.log 2 - 2) := by
    simpa only [series_value_one] using hs.hasSum
  have hd := seriesTerm_derivative_sum 1 (by norm_num)
  rw [series_derivative_one] at hd
  have h : HasSum (fun n : ℕ =>
      (((n : ℝ) * catalan n / 4 ^ n * (harmonic (n + 1) : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ))
      ((2 * Real.pi ^ 2 / 3 - 4 : ℝ) : ℂ) := by
    convert h0.sub hd using 1
    · funext n
      rw [harmonic_factor_one, seriesTerm_one]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · push_cast
      ring
  simpa only [Complex.ofReal_re] using Complex.hasSum_re h

private lemma hasSum_nat_odd_harmonic :
    HasSum (fun n : ℕ =>
      (n : ℝ) * (∑ j ∈ range (n + 2), 1 / (2 * (j : ℝ) + 1)) /
        (((n : ℝ) + 1) * (2 * n + 1) * (2 * n + 3)))
      (13 / 4 - 2 * Real.log 2 - Real.pi ^ 2 / 6) := by
  have hs : Summable (fun n : ℕ => seriesTerm n (3 / 2)) :=
    summable_majorant.of_norm_bounded (fun n => seriesTerm_bound n (3 / 2) (by norm_num))
  have h0 : HasSum (fun n : ℕ => seriesTerm n (3 / 2)) (9 / 2 - 6 * Complex.log 2) := by
    simpa only [series_value_three_halves] using hs.hasSum
  have hd := seriesTerm_derivative_sum (3 / 2) (by norm_num)
  rw [series_derivative_three_halves] at hd
  have h : HasSum (fun n : ℕ =>
      (((n : ℝ) * (∑ j ∈ range (n + 2), 1 / (2 * (j : ℝ) + 1)) /
        (((n : ℝ) + 1) * (2 * n + 1) * (2 * n + 3)) : ℝ) : ℂ))
      ((13 / 4 - 2 * Real.log 2 - Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    convert (h0.mul_left (4 / 9)).sub (hd.mul_left (1 / 6)) using 1
    · funext n
      rw [harmonic_factor_three_halves, seriesTerm_three_halves]
      push_cast
      ring
    · push_cast
      rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      ring
  simpa only [Complex.ofReal_re] using Complex.hasSum_re h

@[expose] public section

/-- **Special values of the $n$-weighted Catalan–harmonic series.** Let $C_n$ be the $n$-th
Catalan number, $H_k = \sum_{j=1}^{k} 1/j$ the $k$-th harmonic number and
$O_k = \sum_{j=1}^{k} 1/(2j-1)$ the $k$-th odd harmonic number. Then
$$\sum_{n=0}^{\infty} \frac{n\,C_n H_{n+1}}{4^n (n+1)} = \frac{2\pi^2}{3} - 4$$
and
$$\sum_{n=0}^{\infty} \frac{n\,O_{n+2}}{(n+1)(2n+1)(2n+3)} =
\frac{13}{4} - 2\ln 2 - \frac{\pi^2}{6}.$$

Source: Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 7, particular cases and identity (16)
(`integers-2025-A18-thm-7`). -/
public theorem tsum_nat_mul_catalan_mul_harmonic_special :
    ∑' n : ℕ, (n : ℝ) * catalan n / 4 ^ n * (harmonic (n + 1) : ℝ) / ((n : ℝ) + 1) =
        2 * Real.pi ^ 2 / 3 - 4 ∧
      ∑' n : ℕ, (n : ℝ) * (∑ j ∈ Finset.range (n + 2), 1 / (2 * (j : ℝ) + 1)) /
          (((n : ℝ) + 1) * (2 * n + 1) * (2 * n + 3)) =
        13 / 4 - 2 * Real.log 2 - Real.pi ^ 2 / 6
    := by
  exact ⟨hasSum_nat_catalan_harmonic.tsum_eq, hasSum_nat_odd_harmonic.tsum_eq⟩

end

end MetaMathlibExt
