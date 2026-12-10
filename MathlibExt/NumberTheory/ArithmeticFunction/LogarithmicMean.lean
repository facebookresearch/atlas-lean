/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Ordinary and logarithmic means

## References

* A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes,
  Fall 2005, version 2013.01.07, §2.3.3, Theorems 2.13 and 2.14, pp. 60–62.
-/

open Filter Finset Asymptotics
open scoped Topology

namespace ArithmeticFunction

-- Real cutoffs give the same limits as integer cutoffs, after accounting for their denominators.
private def partialSum (f : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range n, f (i + 1)
private noncomputable def avg (f : ℕ → ℂ) (n : ℕ) := partialSum f n / n
private noncomputable def weighted (f : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range n, f (i + 1) / (i + 1)
private noncomputable def w (i : ℕ) : ℝ := (i + 1 : ℝ)⁻¹

private theorem sum_w (n : ℕ) : ∑ i ∈ range n, w i = (harmonic n : ℝ) := by
  simp [w, harmonic]

-- If u(n) is the arithmetic mean, summation by parts replaces the logarithmically
-- weighted sum with u(n) plus the sum of u(k)/(k + 1) for k < n.
private lemma by_parts (f : ℕ → ℂ) (n : ℕ) :
    weighted f n = avg f n + ∑ i ∈ range n, w i • avg f i := by
  induction n with
  | zero => simp [weighted, avg, partialSum]
  | succ n ih =>
    rw [weighted, sum_range_succ, ← weighted, ih, sum_range_succ]
    simp only [avg, partialSum, sum_range_succ, Nat.cast_add_one, w, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]
    by_cases hn : n = 0
    · simp [hn]
    · field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn,
        show (n : ℂ) + 1 ≠ 0 by exact_mod_cast n.succ_ne_zero]
      ring

private lemma harmonic_asymptotic :
    (fun n : ℕ ↦ (harmonic n : ℝ)) ~[atTop] (fun n ↦ Real.log n) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact Real.tendsto_harmonic_sub_log.isBigO_one ℝ |>.trans_isLittleO
    (isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp hlog)))

private lemma natural_mean (f : ℕ → ℂ) {A : ℂ} (h : Tendsto (avg f) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ ↦ weighted f n / (Real.log n : ℂ)) atTop (𝓝 A) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : (fun i : ℕ ↦ w i • (avg f i - A)) =o[atTop] w := by
    simpa only [smul_eq_mul, mul_one] using (isBigO_refl w atTop).smul_isLittleO
      ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.mpr h))
  have herr := he.sum_range (fun i ↦ by dsimp [w]; positivity)
    (by simpa only [sum_w] using harmonic_asymptotic.symm.tendsto_atTop hlog)
  simp only [sum_w] at herr
  have hRem := (herr.trans_isBigO harmonic_asymptotic.isBigO).tendsto_inv_smul_nhds_zero
  have hAvg := hlog.inv_tendsto_atTop.smul h
  have hH := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact (Real.log_pos (by exact_mod_cast hn)).ne')).mp harmonic_asymptotic
  have hh := (hAvg.add hRem).add (hH.smul_const A)
  simp only [zero_smul, add_zero, zero_add, one_smul] at hh
  apply hh.congr
  intro n
  change (Real.log n)⁻¹ • avg f n + (Real.log n)⁻¹ • (∑ i ∈ range n, w i • (avg f i - A)) +
    ((harmonic n : ℝ) / Real.log n) • A = _
  simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, sum_w]
  rw [by_parts, smul_sub, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    Complex.real_smul, Complex.real_smul, Complex.ofReal_div]
  simp only [Complex.ofReal_inv]
  ring


private lemma real_log_mean (f : ℕ → ℂ) {A : ℂ}
    (hn : Tendsto (fun n : ℕ ↦ weighted f n / (Real.log n : ℂ)) atTop (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ (∑ i ∈ range ⌊x⌋₊, f (i + 1) / (i + 1)) / (Real.log x : ℂ))
      atTop (𝓝 A) := by
  have hfloor := (isEquivalent_nat_floor (R := ℝ)).log tendsto_id
  have hl := (isEquivalent_iff_tendsto_one (Real.tendsto_log_atTop.eventually_ne_atTop 0)).mp hfloor
  have ht := hn.comp (tendsto_nat_floor_atTop (α := ℝ))
  have hh := ht.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hl)
  rw [Complex.ofReal_one, mul_one] at hh
  apply hh.congr'
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually_gt_atTop 1] with x hx
  simp only [Function.comp_apply, Pi.div_apply, Complex.ofReal_div, weighted]
  have hp : 0 < Real.log (⌊x⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast hx)
  exact div_mul_div_cancel₀ (by exact_mod_cast hp.ne')

/-- **Ordinary means imply logarithmic means.** If a complex-valued arithmetic function $f$
satisfies $x^{-1}\sum_{1\le n\le x}f(n)\to A$ as $x\to\infty$ on the positive real axis,
then $(\log x)^{-1}\sum_{1\le n\le x} f(n)/n\to A$. Hildebrand, §2.3.3, Theorem 2.13, p. 61. -/
public theorem tendsto_logarithmicMean_of_tendsto_mean (f : ℕ → ℂ) (A : ℂ)
    (h : Tendsto (fun x : ℝ ↦ (∑ i ∈ range ⌊x⌋₊, f (i + 1)) / (x : ℂ)) atTop (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ (∑ i ∈ range ⌊x⌋₊, f (i + 1) / (i + 1)) / (Real.log x : ℂ))
      atTop (𝓝 A) := by
  have hn : Tendsto (avg f) atTop (𝓝 A) := by
    change Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, f (i + 1)) / n) atTop (𝓝 A)
    simpa [Function.comp_def] using h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact real_log_mean f (natural_mean f hn)

-- Count the powers of two up to n, with the empty count at n = 0.
private def countTwo (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log 2 n + 1

private noncomputable def dyadic (n : ℕ) : ℂ := n * ((countTwo n : ℂ) - countTwo (n - 1))

private theorem weighted_dyadic (n : ℕ) : weighted dyadic n = countTwo n := by
  induction n with
  | zero => simp [weighted, countTwo]
  | succ n ih =>
    rw [weighted, sum_range_succ, ← weighted, ih]
    simp only [dyadic, Nat.cast_add_one, Nat.add_sub_cancel, mul_div_cancel_left₀ _
      (show (n : ℂ) + 1 ≠ 0 by exact_mod_cast n.succ_ne_zero)]
    ring

private theorem logMean_dyadic : Tendsto (fun n : ℕ ↦ weighted dyadic n / (Real.log n : ℂ))
    atTop (𝓝 (1 / (Real.log 2 : ℂ))) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hb).div_const (Real.log 2)
  have h := ht.add hl.inv_tendsto_atTop
  have hr : Tendsto (fun n : ℕ ↦ (countTwo n : ℝ) / Real.log n) atTop (𝓝 (1 / Real.log 2)) := by
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    have he : ⌊Real.logb 2 n⌋₊ = Nat.log 2 n := Real.natFloor_logb_natCast 2 n
    simp only [Function.comp_apply, countTwo, ite_eq_right (by omega : n ≠ 0),
      Nat.cast_add_one, Pi.inv_apply, Real.logb]
    field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne',
      (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).ne']
    change ⌊Real.log (n : ℝ) / Real.log 2⌋₊ = Nat.log 2 n at he
    rw [he]
  simpa [weighted_dyadic, Function.comp_def] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp hr

-- Convergence of the ordinary means would force the normalized single terms to vanish.
private lemma term_div_succ {f : ℕ → ℂ} {A : ℂ} (h : Tendsto (avg f) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ ↦ f (n + 1) / (n + 1)) atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ ↦ (n : ℂ) / (n + 1)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hi := Complex.continuous_ofReal.continuousAt.tendsto.comp ht.inv_tendsto_atTop
    have hh := tendsto_const_nhds (x := (1 : ℂ)) |>.sub hi
    simp only [Complex.ofReal_zero, sub_zero] at hh
    apply hh.congr
    intro n
    simp only [Function.comp_apply, Pi.inv_apply, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one]
    field_simp [show (n : ℂ) + 1 ≠ 0 by exact_mod_cast n.succ_ne_zero]
    ring
  have hf := (h.comp (tendsto_add_atTop_nat 1)).sub (h.mul hz)
  rw [mul_one, sub_self] at hf
  apply hf.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, avg, partialSum, sum_range_succ, Nat.cast_add_one]
  field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne',
    show (n : ℂ) + 1 ≠ 0 by exact_mod_cast n.succ_ne_zero]
  ring

/-- **A logarithmic mean without an ordinary mean.** There is a complex-valued arithmetic function
whose logarithmic mean exists and equals $1/\log 2$, but whose ordinary mean does not exist.
Hildebrand, §2.3.3, Theorem 2.14 and its counterexample, p. 62. -/
public theorem exists_logarithmicMean_not_mean : ∃ f : ℕ → ℂ,
    Tendsto (fun x : ℝ ↦ (∑ i ∈ range ⌊x⌋₊, f (i + 1) / (i + 1)) / (Real.log x : ℂ))
      atTop (𝓝 (1 / (Real.log 2 : ℂ))) ∧
    ¬∃ A : ℂ, Tendsto (fun x : ℝ ↦ (∑ i ∈ range ⌊x⌋₊, f (i + 1)) / (x : ℂ)) atTop (𝓝 A) := by
  refine ⟨dyadic, real_log_mean _ logMean_dyadic, ?_⟩
  rintro ⟨A, hA⟩
  have ha : Tendsto (avg dyadic) atTop (𝓝 A) := by
    change Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, dyadic (i + 1)) / n) atTop (𝓝 A)
    simpa [Function.comp_def] using hA.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let N (k : ℕ) := 2 ^ (k + 1) - 1
  have hN : Tendsto N atTop atTop := (tendsto_sub_atTop_nat 1).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp (tendsto_add_atTop_nat 1))
  have hz := (term_div_succ ha).comp hN
  have hone : (fun k ↦ dyadic (N k + 1) / ((N k : ℂ) + 1)) = fun _ ↦ (1 : ℂ) := by
    funext k
    have hp : 0 < 2 ^ (k + 1) := pow_pos (by decide) _
    have hk : 0 < 2 ^ k := pow_pos (by decide) _
    have he : N k + 1 = 2 ^ (k + 1) := Nat.sub_add_cancel hp
    have hlog : Nat.log 2 (N k) = k := Nat.log_eq_of_pow_le_of_lt_pow
      (by dsimp [N]; rw [pow_succ]; omega) (by dsimp [N]; omega)
    have hpos : N k ≠ 0 := by dsimp [N]; rw [pow_succ]; omega
    simp only [dyadic, Nat.add_sub_cancel, Nat.cast_add_one, mul_div_cancel_left₀ _
      (show (N k : ℂ) + 1 ≠ 0 by exact_mod_cast (N k).succ_ne_zero)]
    rw [he]; simp [countTwo, hpos, Nat.log_pow, hlog]
  change Tendsto (fun k ↦ dyadic (N k + 1) / ((N k : ℂ) + 1)) atTop (𝓝 0) at hz
  rw [hone] at hz
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)

end ArithmeticFunction
