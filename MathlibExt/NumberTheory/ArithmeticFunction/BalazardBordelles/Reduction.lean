/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import MathlibExt.NumberTheory.ArithmeticFunction.BalazardBordelles.Tools
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ArithmeticFunction.BalazardBordelles.SmallRange

/-!
# Reduction of Bordellès's explicit bounds on $\sum_{n \le x} \mu(n)/n$ to El Marraki's bounds

Combines `balazard_lemma5`, `bordelles_lemma6`, the kernel-verified small-range bounds on
$(1, 6000]$, and the exact integral `integral_Ioc_abs_mertensSum_685`
($\int_1^{685} |M(t)|\,dt = 2232$) to deduce both inequalities of Bordellès (2015), Theorem `t1`,
from El Marraki's two explicit bounds on $|M(t)|$.
-/

namespace MetaMathlibExt.BalazardBordelles

open scoped ArithmeticFunction.Moebius

private noncomputable abbrev M : ℝ → ℝ := mertensSum
private noncomputable abbrev m : ℝ → ℝ := moebiusDivSum

private lemma integrableOn_abs_M {a b : ℝ} :
    MeasureTheory.IntegrableOn (fun t : ℝ => |M t|) (Set.Ioc a b) := by
  have hM_meas : Measurable (fun u : ℝ => M u) := by
    have hfn : (fun u : ℝ => M u) =
        (fun k : ℤ => ∑ n ∈ Finset.Icc 1 k.toNat, (μ n : ℝ)) ∘ (Int.floor : ℝ → ℤ) := by
      ext u
      unfold M mertensSum
      have hfl : ⌊u⌋₊ = ⌊u⌋.toNat := by
        by_cases hu : 0 ≤ u
        · have := Int.natCast_floor_eq_floor hu
          omega
        · push Not at hu
          have h1 : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          have h2 : ⌊u⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num; linarith)
          omega
      simp [hfl]
    rw [hfn]
    exact (measurable_of_countable _).comp Int.measurable_floor
  have hdom : MeasureTheory.IntegrableOn (fun _ : ℝ => (⌊b⌋₊ : ℝ)) (Set.Ioc a b) :=
    MeasureTheory.integrableOn_const (by simp [Real.volume_Ioc])
  refine hdom.mono' (continuous_abs.measurable.comp hM_meas).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_abs]
  unfold M mertensSum
  calc |∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (μ n : ℝ)|
      ≤ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, |(μ n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases h : Squarefree n
        · simp [ArithmeticFunction.moebius_apply_of_squarefree h]
        · have : μ n = 0 := by unfold ArithmeticFunction.moebius; simp [h]
          simp [this]
    _ = (⌊t⌋₊ : ℝ) := by simp
    _ ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast Nat.floor_mono ht.2

private lemma integral_Ioc_abs_M_split {T x : ℝ} (hT1 : 1 ≤ T) (hTx : T ≤ x) :
    ∫ t in Set.Ioc (1 : ℝ) x, |M t| =
      (∫ t in Set.Ioc (1 : ℝ) T, |M t|) + (∫ t in Set.Ioc T x, |M t|) := by
  have h1 := integrableOn_abs_M (a := (1 : ℝ)) (b := T)
  have h2 := integrableOn_abs_M (a := T) (b := x)
  have hunion : Set.Ioc (1 : ℝ) T ∪ Set.Ioc T x = Set.Ioc (1 : ℝ) x :=
    Set.Ioc_union_Ioc_eq_Ioc hT1 hTx
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) T) (Set.Ioc T x) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc h1 h2]

private lemma integral_Ioc_abs_M_div_log_pow {α C T x : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α) (hT : 1 < T) (hTx : T ≤ x)
    (hM : ∀ t : ℝ, T ≤ t → |M t| ≤ C * t / (Real.log t) ^ α) :
    ∫ t in Set.Ioc T x, |M t| ≤
      C * (((α⁻¹ / 2) *
        (α / (2 * Real.exp 1 * Real.log T) ^ (α / (α + 1)) +
          α ^ (1 / (α + 1))) ^ (α + 1)) * x ^ 2 / (Real.log x) ^ α) := by
  have hint_M := integrableOn_abs_M (a := T) (b := x)
  have hcont : ContinuousOn (fun t : ℝ => t / (Real.log t) ^ α) (Set.Icc T x) := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hT ht.1
    have hlogpos : 0 < Real.log t := Real.log_pos ht1
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_id.div
      ((Real.continuousAt_log (by linarith)).rpow_const (Or.inl hlogpos.ne'))
      (Real.rpow_pos_of_pos hlogpos α).ne'
  have hint_rhs : MeasureTheory.IntegrableOn (fun t : ℝ => C * (t / (Real.log t) ^ α))
      (Set.Ioc T x) :=
    (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul C
  have hmono : ∫ t in Set.Ioc T x, |M t| ≤ ∫ t in Set.Ioc T x, C * (t / (Real.log t) ^ α) := by
    refine MeasureTheory.setIntegral_mono_on hint_M hint_rhs measurableSet_Ioc fun t ht => ?_
    have h := hM t ht.1.le
    simpa [mul_div_assoc] using h
  rw [MeasureTheory.integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (bordelles_lemma6 hT hα hTx) hC)

/-! ### Elementary log and monotonicity bounds for the numerical assembly -/

private lemma log_685_gt : (6.529 : ℝ) < Real.log 685 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 := Real.exp_one_lt_d9
  have hsplit : Real.exp (6.529 : ℝ) = Real.exp 1 ^ 6 * Real.exp (0.529 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hfrac : Real.exp (0.529 : ℝ) < 1.6975 := by
    have h := Real.exp_bound (x := (0.529 : ℝ)) (by norm_num) (n := 6) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero] at h
    have h1 := (abs_sub_le_iff.mp h).1
    norm_num [Nat.factorial] at h1
    linarith
  rw [hsplit]
  have hp6 : Real.exp 1 ^ 6 < (2.7182818286 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
  have hprod : Real.exp 1 ^ 6 * Real.exp (0.529 : ℝ) < (2.7182818286 : ℝ) ^ 6 * 1.6975 :=
    mul_lt_mul'' hp6 hfrac (by positivity) (by positivity)
  have hnum : (2.7182818286 : ℝ) ^ 6 * 1.6975 < 685 := by norm_num
  linarith

private lemma log_6000_lt : Real.log 6000 < 8.7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp1 := Real.exp_one_gt_d9
  have hsplit : Real.exp (8.7 : ℝ) = Real.exp 1 ^ 8 * Real.exp (0.7 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h07 : (2.013 : ℝ) < Real.exp (0.7 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (0.7 : ℝ)) (by norm_num) 6
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith
  rw [hsplit]
  have hp8 : (2.7182818283 : ℝ) ^ 8 < Real.exp 1 ^ 8 :=
    pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
  nlinarith

private lemma log_6000_gt : (8.69 : ℝ) < Real.log 6000 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 := Real.exp_one_lt_d9
  have hsplit : Real.exp (8.69 : ℝ) = Real.exp 1 ^ 8 * Real.exp (0.69 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h069 : Real.exp (0.69 : ℝ) < 1.995 := by
    have h := Real.exp_bound (x := (0.69 : ℝ)) (by norm_num) (n := 6) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero] at h
    have h1 := (abs_sub_le_iff.mp h).1
    norm_num [Nat.factorial] at h1
    linarith
  rw [hsplit]
  have hp8 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 :=
    pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
  nlinarith [Real.exp_pos (0.69 : ℝ)]

private lemma log_div_self_anti {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log b / b ≤ Real.log a / a := by
  let f : ℝ → ℝ := fun u => Real.log u / u
  have hf_deriv : ∀ u ∈ Set.Ici (3 : ℝ), HasDerivAt f ((1 - Real.log u) / u ^ 2) u := by
    intro u hu
    have hu0 : 0 < u := by linarith [Set.mem_Ici.mp hu]
    have h := (Real.hasDerivAt_log hu0.ne').div (hasDerivAt_id u) hu0.ne'
    convert h using 1
    · funext v; rfl
    · simp only [id_eq]; field_simp
  have hanti : AntitoneOn f (Set.Ici (3 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 3) ?_ ?_ ?_
    · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu3 : 3 ≤ u := interior_subset hu
      have hu0 : 0 < u := by linarith
      have hlog1 : 1 < Real.log u := by
        have : Real.exp 1 < u := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hu3
        exact (Real.lt_log_iff_exp_lt hu0).mpr this
      rw [(hf_deriv u hu3).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg u)
  exact hanti ha (ha.trans hab) hab

private lemma log_2873_lt_8 : Real.log 2873 < 8 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp1 := Real.exp_one_gt_d9
  have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h8]
  calc (2873 : ℝ) < (2.7182818283 : ℝ) ^ 8 := by norm_num
    _ < Real.exp 1 ^ 8 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)

private lemma log_sq_div_self_anti {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) :
    (Real.log b) ^ 2 / b ≤ (Real.log a) ^ 2 / a := by
  let f : ℝ → ℝ := fun u => (Real.log u) ^ 2 / u
  have hf_deriv : ∀ u ∈ Set.Ici (10 : ℝ),
      HasDerivAt f ((Real.log u * (2 - Real.log u)) / u ^ 2) u := by
    intro u hu
    have hu0 : 0 < u := by linarith [Set.mem_Ici.mp hu]
    have hsq : HasDerivAt (fun v => (Real.log v) ^ 2) (2 * Real.log u * u⁻¹) u := by
      have h := (Real.hasDerivAt_log hu0.ne').pow 2
      convert h using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have h := hsq.div (hasDerivAt_id u) hu0.ne'
    convert h using 1
    · funext v; rfl
    · simp only [id_eq]; field_simp
  have hanti : AntitoneOn f (Set.Ici (10 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 10) ?_ ?_ ?_
    · exact fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu10 : 10 ≤ u := interior_subset hu
      have hu0 : 0 < u := by linarith
      have hlog2 : 2 < Real.log u := by
        have h2 : Real.exp 2 < 10 := by
          have h := Real.exp_one_lt_d9
          have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [he2]
          calc Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
                pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)
            _ < 10 := by norm_num
        exact (Real.lt_log_iff_exp_lt hu0).mpr (lt_of_lt_of_le h2 hu10)
      rw [(hf_deriv u hu10).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg u)
  exact hanti ha (ha.trans hab) hab

/-! ### MacLeod-free Direct Assembly (eliminating Rung 2 via `∫_1^{685} |M(t)| dt = 2232`) -/

private lemma integral_Ioc_abs_M_unit (k : ℕ) :
    ∫ t in Set.Ioc (k : ℝ) ((k : ℝ) + 1), |M t| = |∑ n ∈ Finset.Icc 1 k, (μ n : ℝ)| := by
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ t in Set.Ioo (k : ℝ) ((k : ℝ) + 1), |M t| =
      ∫ _t in Set.Ioo (k : ℝ) ((k : ℝ) + 1), |∑ n ∈ Finset.Icc 1 k, (μ n : ℝ)| := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hfl : ⌊t⌋₊ = k := Nat.floor_eq_iff (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]) |>.mpr
      ⟨ht.1.le, ht.2⟩
    simp only [M, mertensSum, hfl]
  rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
      Real.volume_Ioo]
  have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
  rw [hsub]
  simp

private lemma integral_Ioc_abs_M_nat (N : ℕ) (hN : 1 ≤ N) :
    ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), |M t| =
      ∑ k ∈ Finset.Icc 1 (N - 1), |∑ n ∈ Finset.Icc 1 k, (μ n : ℝ)| := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hsplit := integral_Ioc_abs_M_split (T := (m : ℝ)) (x := ((m + 1 : ℕ) : ℝ))
      (by exact_mod_cast hm) (by exact_mod_cast Nat.le_succ m)
    rw [hsplit, ih]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    rw [hcast, integral_Ioc_abs_M_unit m]
    have hIcc : Finset.Icc 1 (m + 1 - 1) = insert m (Finset.Icc 1 (m - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring

/-- **Exact $L^1$ integral of the Mertens function on $(1, 685]$.** Let
$M(t) = \sum_{1 \le n \le \lfloor t \rfloor} \mu(n)$ (`mertensSum`). Then
$\int_1^{685} |M(t)|\,dt = 2232$. -/
public theorem integral_Ioc_abs_mertensSum_685 :
    ∫ t in Set.Ioc (1 : ℝ) 685, |mertensSum t| = 2232 := by
  have h := integral_Ioc_abs_M_nat 685 (by norm_num)
  norm_num at h
  rw [h, sum_abs_mertensSum_684]

/-- **Reduction of Bordellès (2015) Theorem `t1` to El Marraki's Mertens bounds.** Let
$M(t) = \sum_{1 \le n \le \lfloor t \rfloor} \mu(n)$ (`mertensSum`). Assuming
$|M(t)| \le 0.10917\, t / \log t$ for all $t \ge 685$ and
$|M(t)| \le 362.7\, t / (\log t)^2$ for all $t > 1$, we have:
1. $|\sum_{1 \le n \le \lfloor x \rfloor} \mu(n) / n| < 0.19 / \log x$ for all $x \ge 33$, and
2. $|\sum_{1 \le n \le \lfloor x \rfloor} \mu(n) / n| < 546 / (\log x)^2$ for all $x > 1$.

This avoids MacLeod's linear bound by combining `balazard_lemma5`, `bordelles_lemma6`, the
small-range bounds on $(1, 6000]$, and the exact integral $\int_1^{685} |M(t)|\,dt = 2232$.

Source: Olivier Bordellès, *Some Explicit Estimates for the Möbius Function*,
J. Integer Seq. 18 (2015), Article 15.11.1, Theorem (`t1`). -/
public theorem summatory_moebius_div_bound_of_el_marraki
    (hM1 : ∀ t : ℝ, 685 ≤ t → |mertensSum t| ≤ 0.10917 * t / Real.log t)
    (hM2 : ∀ t : ℝ, 1 < t → |mertensSum t| ≤ 362.7 * t / (Real.log t) ^ 2) :
    (∀ x : ℝ, 33 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n| < (0.19 : ℝ) / Real.log x) ∧
    (∀ x : ℝ, 1 < x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n| < 546 / (Real.log x) ^ 2) := by
  have hpartA : ∀ x : ℝ, 33 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n| < (0.19 : ℝ) / Real.log x := by
    intro x hx33
    by_cases hx6000 : x ≤ 6000
    · exact moebius_div_bound_part_a_small hx33 hx6000
    push Not at hx6000
    have hxpos : 0 < x := by linarith
    have hlogx_gt : 8.69 < Real.log x :=
      lt_trans log_6000_gt (Real.log_lt_log (by norm_num) hx6000)
    have hlogx_pos : 0 < Real.log x := by linarith
    have hbal := balazard_lemma5 (by linarith : (1 : ℝ) ≤ x)
    have hsplit := integral_Ioc_abs_M_split (T := 685) (x := x) (by norm_num) (by linarith)
    have hmain_int := integral_Ioc_abs_M_div_log_pow (α := 1) (C := 0.10917) (T := 685) (x := x)
      (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (fun t ht => by simpa [Real.rpow_one] using hM1 t ht)
    have hC1_le : ((1 : ℝ)⁻¹ / 2) *
        (1 / (2 * Real.exp 1 * Real.log 685) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) +
          (1 : ℝ) ^ (1 / ((1 : ℝ) + 1))) ^ ((1 : ℝ) + 1) ≤ 0.683 := by
      have h2e_gt : 35.4 < 2 * Real.exp 1 * Real.log 685 := by
        have he := Real.exp_one_gt_d9
        have h685 := log_685_gt
        nlinarith
      have hpow_half : (2 * Real.exp 1 * Real.log 685) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) =
          Real.sqrt (2 * Real.exp 1 * Real.log 685) := by
        rw [show (1 : ℝ) / ((1 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
      have hsqrt_gt : 5.94 < Real.sqrt (2 * Real.exp 1 * Real.log 685) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      have hinv_lt : 1 / Real.sqrt (2 * Real.exp 1 * Real.log 685) < 1 / 5.94 :=
        one_div_lt_one_div_of_lt (by norm_num) hsqrt_gt
      have h1pow : (1 : ℝ) ^ (1 / ((1 : ℝ) + 1)) = 1 := Real.one_rpow _
      have hexp2 : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
      rw [hpow_half, h1pow, hexp2, Real.rpow_natCast]
      have hbase_nn : 0 ≤ 1 / Real.sqrt (2 * Real.exp 1 * Real.log 685) + 1 := by positivity
      have hbase_lt : 1 / Real.sqrt (2 * Real.exp 1 * Real.log 685) + 1 < 1 / 5.94 + 1 := by
        linarith
      have hsq_lt := pow_lt_pow_left₀ hbase_lt hbase_nn (by norm_num : 2 ≠ 0)
      norm_num at hsq_lt ⊢
      linarith
    have htail_div :
        (∫ t in Set.Ioc (685 : ℝ) x, |M t|) / x ≤ 0.10917 * 0.683 * x / Real.log x := by
      rw [Real.rpow_one] at hmain_int
      have hstep : ∫ t in Set.Ioc (685 : ℝ) x, |M t| ≤ 0.10917 * (0.683 * x ^ 2 / Real.log x) := by
        refine hmain_int.trans ?_
        gcongr
      calc (∫ t in Set.Ioc (685 : ℝ) x, |M t|) / x
          ≤ (0.10917 * (0.683 * x ^ 2 / Real.log x)) / x := by gcongr
        _ = 0.10917 * 0.683 * x / Real.log x := by field_simp
    have hsmall_const : (2232 : ℝ) / x + 8 / 3 < 0.0046 * x / Real.log x := by
      have hanti := log_div_self_anti (by norm_num : (3 : ℝ) ≤ 6000) hx6000.le
      have h6000 : Real.log 6000 / 6000 < 8.7 / 6000 :=
        div_lt_div_of_pos_right log_6000_lt (by norm_num)
      have hlogx_div : Real.log x / x < 8.7 / 6000 := lt_of_le_of_lt hanti h6000
      have h2232 : (2232 : ℝ) / x < 2232 / 6000 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hx6000
      rw [lt_div_iff₀ hlogx_pos]
      have hmul := (div_lt_iff₀ hxpos).mp hlogx_div
      nlinarith
    have hMx : |M x| ≤ 0.10917 * x / Real.log x := hM1 x (by linarith)
    have htotal : x * |m x| < 0.19 * x / Real.log x := by
      have h1 : x * |m x| ≤ |M x| + (1 / x) * (∫ t in Set.Ioc 1 x, |M t|) + 8 / 3 := hbal
      rw [hsplit, integral_Ioc_abs_mertensSum_685, mul_add] at h1
      have h2 : (1 / x) * 2232 = 2232 / x := by ring
      have h3 : (1 / x) * ∫ t in Set.Ioc (685 : ℝ) x, |M t| ≤
          0.10917 * 0.683 * x / Real.log x := by
        rw [one_div_mul_eq_div]; exact htail_div
      have hsum_coeff : (0.10917 + 0.10917 * 0.683 + 0.0046 : ℝ) < 0.19 := by norm_num
      have hcomb : 0.10917 * x / Real.log x + 0.10917 * 0.683 * x / Real.log x +
          0.0046 * x / Real.log x < 0.19 * x / Real.log x := by
        have : 0.10917 * x / Real.log x + 0.10917 * 0.683 * x / Real.log x +
            0.0046 * x / Real.log x =
            (0.10917 + 0.10917 * 0.683 + 0.0046) * (x / Real.log x) := by ring
        rw [this, mul_div_assoc]
        exact mul_lt_mul_of_pos_right hsum_coeff (div_pos hxpos hlogx_pos)
      linarith
    change |m x| < 0.19 / Real.log x
    have hdiv : x * |m x| < x * (0.19 / Real.log x) := by
      simpa [mul_div_assoc, mul_comm] using htotal
    exact lt_of_mul_lt_mul_left hdiv hxpos.le
  refine ⟨hpartA, ?_⟩
  intro x hx1
  by_cases hx33 : x < 33
  · exact moebius_div_bound_part_b_small hx1 hx33
  push Not at hx33
  by_cases hbig : Real.log x ≤ 2873
  · have hA := hpartA x hx33
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n|
        < 0.19 / Real.log x := hA
      _ = (0.19 * Real.log x) / (Real.log x) ^ 2 := by field_simp
      _ < 546 / (Real.log x) ^ 2 := by gcongr; linarith
  push Not at hbig
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  set T : ℝ := x / Real.log x
  have hlog_log_lt : Real.log (Real.log x) < Real.log x - 2865 := by
    have hsub : Real.log (Real.log x) - Real.log 2873 ≤ (Real.log x - 2873) / 2873 := by
      have h1 : Real.log (Real.log x / 2873) ≤ Real.log x / 2873 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hlogx_pos.ne' (by norm_num)] at h1
      linarith
    linarith [log_2873_lt_8]
  have hlogT_gt : 2865 < Real.log T := by
    simp only [T]
    rw [Real.log_div hxpos.ne' hlogx_pos.ne']
    linarith
  have hT_gt : 10 ^ 6 < T := by
    have hexp : (10 ^ 6 : ℝ) < Real.exp 2865 := by
      have h14 : (10 ^ 6 : ℝ) < Real.exp 14 := by
        have he := Real.exp_one_gt_d9
        have h14e : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h14e]
        calc (10 ^ 6 : ℝ) < (2.7182818283 : ℝ) ^ 14 := by norm_num
          _ < Real.exp 1 ^ 14 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      exact lt_trans h14 (Real.exp_lt_exp.mpr (by norm_num))
    exact lt_trans hexp ((Real.lt_log_iff_exp_lt (div_pos hxpos hlogx_pos)).mp hlogT_gt)
  have hT_lt_x : T < x := by
    simp only [T]; exact div_lt_self hxpos (by linarith)
  have hbal := balazard_lemma5 (by linarith : (1 : ℝ) ≤ x)
  have hsplit1 := integral_Ioc_abs_M_split (T := T) (x := x) (by linarith) hT_lt_x.le
  have hsplit2 := integral_Ioc_abs_M_split (T := 685) (x := T) (by norm_num) (by linarith)
  have hmid_int := integral_Ioc_abs_M_div_log_pow (α := 1) (C := 0.10917) (T := 685) (x := T)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (fun t ht => by simpa [Real.rpow_one] using hM1 t ht)
  have hC1_le : ((1 : ℝ)⁻¹ / 2) *
      (1 / (2 * Real.exp 1 * Real.log 685) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) +
        (1 : ℝ) ^ (1 / ((1 : ℝ) + 1))) ^ ((1 : ℝ) + 1) ≤ 0.683 := by
    have h2e_gt : 35.4 < 2 * Real.exp 1 * Real.log 685 := by
      have he := Real.exp_one_gt_d9; have h685 := log_685_gt; nlinarith
    have hpow_half : (2 * Real.exp 1 * Real.log 685) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) =
        Real.sqrt (2 * Real.exp 1 * Real.log 685) := by
      rw [show (1 : ℝ) / ((1 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
    have hsqrt_gt : 5.94 < Real.sqrt (2 * Real.exp 1 * Real.log 685) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hinv_lt : 1 / Real.sqrt (2 * Real.exp 1 * Real.log 685) < 1 / 5.94 :=
      one_div_lt_one_div_of_lt (by norm_num) hsqrt_gt
    have h1pow : (1 : ℝ) ^ (1 / ((1 : ℝ) + 1)) = 1 := Real.one_rpow _
    have hexp2 : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
    rw [hpow_half, h1pow, hexp2, Real.rpow_natCast]
    have hbase_nn : 0 ≤ 1 / Real.sqrt (2 * Real.exp 1 * Real.log 685) + 1 := by positivity
    have hbase_lt : 1 / Real.sqrt (2 * Real.exp 1 * Real.log 685) + 1 < 1 / 5.94 + 1 := by linarith
    have hsq_lt := pow_lt_pow_left₀ hbase_lt hbase_nn (by norm_num : 2 ≠ 0)
    norm_num at hsq_lt ⊢
    linarith
  have hmid_div : (∫ t in Set.Ioc (685 : ℝ) T, |M t|) / x ≤
      0.001 * x / (Real.log x) ^ 2 := by
    rw [Real.rpow_one] at hmid_int
    have hstep : ∫ t in Set.Ioc (685 : ℝ) T, |M t| ≤ 0.10917 * (0.683 * T ^ 2 / Real.log T) := by
      refine hmid_int.trans ?_; gcongr
    have hTsq : T ^ 2 = x ^ 2 / (Real.log x) ^ 2 := by simp only [T, div_pow]
    calc (∫ t in Set.Ioc (685 : ℝ) T, |M t|) / x
        ≤ (0.10917 * (0.683 * T ^ 2 / Real.log T)) / x := by gcongr
      _ ≤ (0.10917 * (0.683 * T ^ 2 / 2865)) / x := by gcongr
      _ = (0.10917 * 0.683 / 2865) * x / (Real.log x) ^ 2 := by rw [hTsq]; field_simp
      _ ≤ 0.001 * x / (Real.log x) ^ 2 := by gcongr; norm_num
  have hmain_int := integral_Ioc_abs_M_div_log_pow (α := 2) (C := 362.7) (T := T) (x := x)
    (by norm_num) (by norm_num) (by linarith) hT_lt_x.le
    (fun t ht => by
      have h := hM2 t (by linarith)
      rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hC2_le : ((2 : ℝ)⁻¹ / 2) *
      (2 / (2 * Real.exp 1 * Real.log T) ^ ((2 : ℝ) / ((2 : ℝ) + 1)) +
        (2 : ℝ) ^ (1 / ((2 : ℝ) + 1))) ^ ((2 : ℝ) + 1) ≤ 0.5045 := by
    have h2eT_gt : (24 : ℝ) ^ 3 < 2 * Real.exp 1 * Real.log T := by
      have he := Real.exp_one_gt_d9; nlinarith
    have hpow23 : (24 : ℝ) ^ 2 < (2 * Real.exp 1 * Real.log T) ^ ((2 : ℝ) / ((2 : ℝ) + 1)) := by
      have h24 : (24 : ℝ) ^ 2 = ((24 : ℝ) ^ 3) ^ ((2 : ℝ) / ((2 : ℝ) + 1)) := by
        rw [← Real.rpow_natCast (24 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h24]; exact Real.rpow_lt_rpow (by positivity) h2eT_gt (by norm_num)
    have h2cube : (2 : ℝ) ^ (1 / ((2 : ℝ) + 1)) < 1.26 := by
      have h126 : (2 : ℝ) < (1.26 : ℝ) ^ 3 := by norm_num
      have h := Real.rpow_lt_rpow (by norm_num) h126 (show (0 : ℝ) < 1 / ((2 : ℝ) + 1) by norm_num)
      have hrhs : ((1.26 : ℝ) ^ 3) ^ (1 / ((2 : ℝ) + 1)) = 1.26 := by
        rw [← Real.rpow_natCast (1.26 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
      rwa [hrhs] at h
    have hdiv_lt : 2 / (2 * Real.exp 1 * Real.log T) ^ ((2 : ℝ) / ((2 : ℝ) + 1)) < 2 / 576 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    have h3eq : (2 : ℝ) + 1 = 3 := by norm_num
    rw [h3eq] at hdiv_lt h2cube ⊢
    have hbase_nn : 0 ≤ 2 / (2 * Real.exp 1 * Real.log T) ^ ((2 : ℝ) / 3) +
        (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have hbase_lt : 2 / (2 * Real.exp 1 * Real.log T) ^ ((2 : ℝ) / 3) +
        (2 : ℝ) ^ ((1 : ℝ) / 3) < 2 / 576 + 1.26 := by linarith
    have hcube_eq : (2 / (2 * Real.exp 1 * Real.log T) ^ ((2 : ℝ) / 3) +
        (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) =
        (2 / (2 * Real.exp 1 * Real.log T) ^ ((2 : ℝ) / 3) +
        (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hcube_eq]
    have hcube_lt := pow_lt_pow_left₀ hbase_lt hbase_nn (by norm_num : 3 ≠ 0)
    norm_num at hcube_lt ⊢
    linarith
  have htail_div : (∫ t in Set.Ioc T x, |M t|) / x ≤ 362.7 * 0.5045 * x / (Real.log x) ^ 2 := by
    have hrpow2 : (Real.log x) ^ (2 : ℝ) = (Real.log x) ^ 2 := Real.rpow_two (Real.log x)
    rw [hrpow2] at hmain_int
    have hstep : ∫ t in Set.Ioc T x, |M t| ≤ 362.7 * (0.5045 * x ^ 2 / (Real.log x) ^ 2) := by
      refine hmain_int.trans ?_; gcongr
    calc (∫ t in Set.Ioc T x, |M t|) / x
        ≤ (362.7 * (0.5045 * x ^ 2 / (Real.log x) ^ 2)) / x := by gcongr
      _ = 362.7 * 0.5045 * x / (Real.log x) ^ 2 := by field_simp
  have hconst : (2232 : ℝ) / x + 8 / 3 < 0.01 * x / (Real.log x) ^ 2 := by
    have hx_gt : Real.exp 2873 < x := (Real.lt_log_iff_exp_lt hxpos).mp hbig
    have he10 : (10 : ℝ) ≤ Real.exp 2873 := by
      have h3 : (10 : ℝ) < Real.exp 3 := by
        have he := Real.exp_one_gt_d9
        have h3e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3e]
        calc (10 : ℝ) < (2.7182818283 : ℝ) ^ 3 := by norm_num
          _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      exact (lt_trans h3 (Real.exp_lt_exp.mpr (by norm_num))).le
    have hanti := log_sq_div_self_anti he10 hx_gt.le
    rw [Real.log_exp] at hanti
    have h2873_bound : (2873 : ℝ) ^ 2 / Real.exp 2873 < 0.001 := by
      have hexp : (10 ^ 10 : ℝ) < Real.exp 2873 := by
        have h24 : (10 ^ 10 : ℝ) < Real.exp 24 := by
          have he := Real.exp_one_gt_d9
          have h24e : Real.exp 24 = Real.exp 1 ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h24e]
          calc (10 ^ 10 : ℝ) < (2.7182818283 : ℝ) ^ 24 := by norm_num
            _ < Real.exp 1 ^ 24 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        exact lt_trans h24 (Real.exp_lt_exp.mpr (by norm_num))
      rw [div_lt_iff₀ (Real.exp_pos _)]; nlinarith
    have hls : (Real.log x) ^ 2 / x < 0.001 := lt_of_le_of_lt hanti h2873_bound
    have h2232 : (2232 : ℝ) / x < 1 := by
      rw [div_lt_one hxpos]; linarith
    rw [lt_div_iff₀ (sq_pos_of_pos hlogx_pos)]
    have := (div_lt_iff₀ hxpos).mp hls
    nlinarith
  have hMx : |M x| ≤ 362.7 * x / (Real.log x) ^ 2 := hM2 x (by linarith)
  have htotal : x * |m x| < 546 * x / (Real.log x) ^ 2 := by
    have h1 : x * |m x| ≤ |M x| + (1 / x) * (∫ t in Set.Ioc 1 x, |M t|) + 8 / 3 := hbal
    rw [hsplit1, hsplit2, integral_Ioc_abs_mertensSum_685, mul_add, mul_add] at h1
    have h2 : (1 / x) * 2232 = 2232 / x := by ring
    have h3 : (1 / x) * ∫ t in Set.Ioc (685 : ℝ) T, |M t| ≤ 0.001 * x / (Real.log x) ^ 2 := by
      rw [one_div_mul_eq_div]; exact hmid_div
    have h4 : (1 / x) * ∫ t in Set.Ioc T x, |M t| ≤ 362.7 * 0.5045 * x / (Real.log x) ^ 2 := by
      rw [one_div_mul_eq_div]; exact htail_div
    have hsum_coeff : (362.7 + 0.001 + 362.7 * 0.5045 + 0.01 : ℝ) < 546 := by norm_num
    have hcomb : 362.7 * x / (Real.log x) ^ 2 + 0.001 * x / (Real.log x) ^ 2 +
        362.7 * 0.5045 * x / (Real.log x) ^ 2 + 0.01 * x / (Real.log x) ^ 2 <
        546 * x / (Real.log x) ^ 2 := by
      have : 362.7 * x / (Real.log x) ^ 2 + 0.001 * x / (Real.log x) ^ 2 +
          362.7 * 0.5045 * x / (Real.log x) ^ 2 + 0.01 * x / (Real.log x) ^ 2 =
          (362.7 + 0.001 + 362.7 * 0.5045 + 0.01) * (x / (Real.log x) ^ 2) := by ring
      rw [this, mul_div_assoc]
      exact mul_lt_mul_of_pos_right hsum_coeff (div_pos hxpos (sq_pos_of_pos hlogx_pos))
    linarith
  change |m x| < 546 / (Real.log x) ^ 2
  have hdiv : x * |m x| < x * (546 / (Real.log x) ^ 2) := by
    simpa [mul_div_assoc, mul_comm] using htotal
  exact lt_of_mul_lt_mul_left hdiv hxpos.le

end MetaMathlibExt.BalazardBordelles
